import CollinearScattering.TangentSpine
import CollinearScattering.NearEjection
import CollinearScattering.AccumulationFinal
import CollinearScattering.OutgoingC1
import CollinearScattering.ShadowSpine

/-!
# Completion and outcome near a member, uniformly on a compact family (SH3 of `ShadowSpine.lean`)

`phys_of`: the statement `MatchingSpine.PhysStatement` (with admissibility of the family in the
hypothesis), with explicit hypotheses.

* `newtonOn_sim`: rotations and similarities `q ↦ c q (u t)`, `p ↦ c u p (u t)` with
  `c³ u² = 1` carry local motions to local motions.
* `cm_mom_at`: centre of mass and momentum zero at a later time give them at `T₀`.
* `forward_limit`, `backward_limit`: near the state of a hyperbolic ejection, forward motions
  have outgoing velocities close to those of the ejection, and reversed motions complete to
  global solutions whose past velocity limits are close to minus them.
* `core`: at a member normalized by `Z₁ = 1`, every reversed motion whose reduced vector is close
  completes, after rotation and rescaling, with outcome close to the rotated member outcome; and
  every ejection with close reduced vector has close outcome.
* `phys_of`: the uniform statement, by a compactness argument.
-/

open Set Filter Topology Metric

namespace CollinearScattering.ShadowPhys

open CollinearScattering CollinearScattering.Reduced CollinearScattering.GlobalGluing
open CollinearScattering.LagrangeSide CollinearScattering.EjectionFamily
open CollinearScattering.FullImage

noncomputable section

/-! ## Similarities and rotations of local motions -/

theorem newtonOn_sim {Q P : ℝ → Fin 3 → Pt} {V : Set ℝ} (h : NewtonOn 1 (fun _ => 1) Q P V)
    {c u k : ℝ} (hc : 0 < c) (hu : 0 < u) (hk : k = c * u) (hcu : c ^ 3 * u ^ 2 = 1) (α : ℝ) :
    NewtonOn 1 (fun _ => 1) (fun t i => c • rot α (Q (u * t) i))
      (fun t i => k • rot α (P (u * t) i)) ((fun t => u * t) ⁻¹' V) := by
  intro t ht
  obtain ⟨hf, hv, hn⟩ := h (u * t) ht
  have hlin : HasDerivAt (fun t : ℝ => u * t) u t := by
    simpa using (hasDerivAt_id t).const_mul u
  refine ⟨fun i j hij e => hf i j hij (rot_injective α (smul_right_injective Pt hc.ne' e)),
    fun i => ?_, fun i => ?_⟩
  · have h1 := ((rotCLM α).hasFDerivAt.comp_hasDerivAt t ((hv i).scomp t hlin)).const_smul c
    refine h1.congr_deriv ?_
    show c • rot α (u • P (u * t) i) = k • rot α (P (u * t) i)
    rw [rot_smul, smul_smul, hk]
  · have h1 := ((rotCLM α).hasFDerivAt.comp_hasDerivAt t ((hn i).scomp t hlin)).const_smul k
    refine h1.congr_deriv ?_
    have e1 : accel 1 (fun _ => (1 : ℝ)) (fun j => c • rot α (Q (u * t) j)) i
        = (c ^ 2)⁻¹ • accel 1 (fun _ => (1 : ℝ)) (fun j => rot α (Q (u * t) j)) i :=
      accel_smul 1 _ (fun j => rot α (Q (u * t) j)) i hc
    have e2 : accel 1 (fun _ => (1 : ℝ)) (fun j => rot α (Q (u * t) j)) i
        = rot α (accel 1 (fun _ => (1 : ℝ)) (Q (u * t)) i) :=
      accel_map (rotCLM α) (norm_rot α) (Q (u * t)) i
    show k • rot α (u • accel 1 (fun _ => (1 : ℝ)) (Q (u * t)) i)
      = accel 1 (fun _ => (1 : ℝ)) (fun j => c • rot α (Q (u * t) j)) i
    rw [e1, e2, rot_smul, smul_smul]
    congr 1
    rw [hk]
    field_simp
    linear_combination hcu

/-- Time reversal of a global solution about the time `s`. -/
lemma newtonOn_rev {Q P : ℝ → Fin 3 → Pt} (h : IsSolution 1 (fun _ => 1) Q P) (s : ℝ) :
    NewtonOn 1 (fun _ => 1) (fun u => Q (s - u)) (fun u => -P (s - u)) univ := by
  intro t _
  have hd : HasDerivAt (fun x : ℝ => s - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub s
  refine ⟨fun i j hij => h.collisionFree (s - t) i j hij, fun i => ?_, fun i => ?_⟩
  · have h1 := (h.velocity (s - t) i).scomp t hd
    simpa [Function.comp_def] using h1
  · have h1 := ((h.newton (s - t) i).scomp t hd).neg
    simp only [Function.comp_def, neg_smul, one_smul, neg_neg] at h1
    exact h1

/-! ## Conservation of the centre of mass and of the momentum -/

lemma cm_mom_at {Q P : ℝ → Fin 3 → Pt} {V : Set ℝ} {T₀ t₁ : ℝ} (hTV : Ici T₀ ⊆ V)
    (hN : NewtonOn 1 (fun _ => 1) Q P V) (ht₁ : T₀ ≤ t₁)
    (hq : Q t₁ 0 + Q t₁ 1 + Q t₁ 2 = 0) (hp : P t₁ 0 + P t₁ 1 + P t₁ 2 = 0) :
    Q T₀ 0 + Q T₀ 1 + Q T₀ 2 = 0 ∧ P T₀ 0 + P T₀ 1 + P T₀ 2 = 0 := by
  have hI : ∀ x ∈ Icc T₀ t₁, x ∈ V := fun x hx => hTV hx.1
  have hPd : ∀ x ∈ Icc T₀ t₁, HasDerivAt (fun s => P s 0 + P s 1 + P s 2) 0 x := by
    intro x hx
    obtain ⟨-, -, hn⟩ := hN x (hI x hx)
    have h1 := ((hn 0).add (hn 1)).add (hn 2)
    have hs := LagrangeEjection.sum_accel_unit (Q x)
    rw [Fin.sum_univ_three] at hs
    rwa [hs] at h1
  have hPc : ∀ x ∈ Icc T₀ t₁, P x 0 + P x 1 + P x 2 = P T₀ 0 + P T₀ 1 + P T₀ 2 :=
    constant_of_has_deriv_right_zero
      (fun x hx => (hPd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hPd x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
  have hP0 : P T₀ 0 + P T₀ 1 + P T₀ 2 = 0 := by
    rw [← hPc t₁ ⟨ht₁, le_rfl⟩]; exact hp
  have hQd : ∀ x ∈ Icc T₀ t₁, HasDerivAt (fun s => Q s 0 + Q s 1 + Q s 2) 0 x := by
    intro x hx
    obtain ⟨-, hv, -⟩ := hN x (hI x hx)
    have h1 := ((hv 0).add (hv 1)).add (hv 2)
    rwa [hPc x hx, hP0] at h1
  have hQc : ∀ x ∈ Icc T₀ t₁, Q x 0 + Q x 1 + Q x 2 = Q T₀ 0 + Q T₀ 1 + Q T₀ 2 :=
    constant_of_has_deriv_right_zero
      (fun x hx => (hQd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hQd x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
  exact ⟨by rw [← hQc t₁ ⟨ht₁, le_rfl⟩]; exact hq, hP0⟩

/-! ## Forward and backward limits near a hyperbolic ejection -/

theorem forward_limit {q₀ p₀ : ℝ → Fin 3 → Pt} {L₀ b₀ : Fin 3 → Pt}
    (hej : IsEjection 1 (fun _ => 1) q₀ p₀ L₀ b₀) (hb : ∀ i j, i ≠ j → b₀ i ≠ b₀ j)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (q p : ℝ → Fin 3 → Pt) (a t : ℝ), a < t → NewtonOn 1 (fun _ => 1) q p (Ioi a) →
      ‖q t - q₀ t₀‖ < δ → ‖p t - p₀ t₀‖ < δ →
      ∃ b' : Fin 3 → Pt, (∀ i, Tendsto (fun u => p u i) atTop (𝓝 (b' i))) ∧ ‖b' - b₀‖ < ε := by
  obtain ⟨δ, hδ, H⟩ := exists_forward_solution_near_ejection_outgoing zero_le_one
    (fun _ => zero_le_one) hej hb ht₀ hε
  refine ⟨δ, hδ, fun q p a t hat hN hq hp => ?_⟩
  obtain ⟨X, Y, η, b', hη, hX0, hY0, hsol, hlim, hb'⟩ := H (q t) (p t) hq hp
  have hN' : NewtonOn 1 (fun _ => 1) (fun u => X (u - t)) (fun u => Y (u - t))
      (Ioi (t - η)) := by
    intro u hu
    have hu' : -η < u - t := by have : t - η < u := hu; linarith
    obtain ⟨h1, h2, h3⟩ := hsol (u - t) hu'
    exact ⟨h1, fun i => (h2 i).comp_sub_const u t, fun i => (h3 i).comp_sub_const u t⟩
  have hU : t ∈ Ioi (max a (t - η)) := max_lt hat (by linarith)
  have hsub1 : Ioi (max a (t - η)) ⊆ Ioi a := fun x (hx : max a (t - η) < x) =>
    show a < x from lt_of_le_of_lt (le_max_left _ _) hx
  have hsub2 : Ioi (max a (t - η)) ⊆ Ioi (t - η) := fun x (hx : max a (t - η) < x) =>
    show t - η < x from lt_of_le_of_lt (le_max_right _ _) hx
  have heq := NewtonOn.eqOn zero_le_one (fun _ => zero_le_one) (hN.mono hsub1) (hN'.mono hsub2)
    isOpen_Ioi isPreconnected_Ioi hU (by simp [hX0]) (by simp [hY0])
  have hs : Tendsto (fun u : ℝ => u - t) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-t) tendsto_id
  refine ⟨b', fun i => ?_, hb'⟩
  refine ((hlim i).comp hs).congr' ?_
  filter_upwards [eventually_gt_atTop (max a (t - η))] with u hu
  exact (congrFun (heq u hu).2 i).symm

theorem backward_limit {q₀ p₀ : ℝ → Fin 3 → Pt} {L₀ b₀ : Fin 3 → Pt}
    (hej : IsEjection 1 (fun _ => 1) q₀ p₀ L₀ b₀) (hb : ∀ i j, i ≠ j → b₀ i ≠ b₀ j)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (Q P : ℝ → Fin 3 → Pt) (V : Set ℝ) (s : ℝ), IsOpen V → Ici s ⊆ V →
      NewtonOn 1 (fun _ => 1) Q P V → ‖Q s - q₀ t₀‖ < δ → ‖P s + p₀ t₀‖ < δ →
      ∃ (Q' P' : ℝ → Fin 3 → Pt) (b' : Fin 3 → Pt), IsSolution 1 (fun _ => 1) Q' P' ∧
        (∀ t, s ≤ t → Q' t = Q t ∧ P' t = P t) ∧
        (∀ i, Tendsto (fun t => P' t i) atBot (𝓝 (-b' i))) ∧ ‖b' - b₀‖ < ε ∧
        ∀ i j, i ≠ j → b' i ≠ b' j := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp OutgoingC1.isOpen_distinct b₀ hb
  obtain ⟨δ₁, hδ₁, H1⟩ := backward_completion zero_le_one (fun _ => zero_le_one) hej hb ht₀
  obtain ⟨δ₂, hδ₂, H2⟩ := forward_limit hej hb ht₀ (lt_min hε hr)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun Q P V s hV hsV hN hQ hP => ?_⟩
  obtain ⟨Q', P', hsol, hE⟩ := H1 Q P V s hV hsV hN (hQ.trans_le (min_le_left _ _))
    (hP.trans_le (min_le_left _ _))
  obtain ⟨eQ, eP⟩ := hE s le_rfl
  have hR := newtonOn_rev hsol s
  have hq0 : ‖(fun u => Q' (s - u)) 0 - q₀ t₀‖ < δ₂ := by
    simp only [sub_zero]; rw [eQ]; exact hQ.trans_le (min_le_right _ _)
  have hp0 : ‖(fun u => -P' (s - u)) 0 - p₀ t₀‖ < δ₂ := by
    simp only [sub_zero]
    rw [eP, show -P s - p₀ t₀ = -(P s + p₀ t₀) by abel, norm_neg]
    exact hP.trans_le (min_le_right _ _)
  obtain ⟨b', hlim, hb'⟩ := H2 _ _ (-1) 0 (by norm_num) (hR.mono (subset_univ _)) hq0 hp0
  have hu : Tendsto (fun t : ℝ => s - t) atBot atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left atBot s tendsto_neg_atBot_atTop
  refine ⟨Q', P', b', hsol, hE, fun i => ?_, hb'.trans_le (min_le_left _ _), ?_⟩
  · have h1 := ((hlim i).comp hu).neg
    refine h1.congr fun t => ?_
    simp
  · have : b' ∈ ball b₀ r := by
      rw [mem_ball, dist_eq_norm]; exact hb'.trans_le (min_le_right _ _)
    exact hball this

/-! ## The core estimate at a normalized member -/

lemma negV_sub (p p₀ : ℝ → Fin 3 → Pt) (t t₀ : ℝ) :
    negV p t - negV p₀ t₀ = -(p t - p₀ t₀) := by
  funext i
  simp only [negV, Pi.sub_apply, Pi.neg_apply]
  abel

lemma negV_mom {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt}
    (h : IsEjection 1 (fun _ => 1) q p L b) (hb : ∑ i, b i = 0) {t : ℝ} (ht : 0 < t) :
    negV p t 0 + negV p t 1 + negV p t 2 = 0 := by
  have := h.momentum_zero hb ht
  unfold negV
  rw [← neg_add, ← neg_add, this, neg_zero]

theorem core {q₀ p₀ : ℝ → Fin 3 → Pt} {L₀ b₀ : Fin 3 → Pt}
    (hej : IsEjection 1 (fun _ => 1) q₀ p₀ L₀ b₀) (hb : ∑ i, b₀ i = 0)
    (hd : ∀ i j, i ≠ j → b₀ i ≠ b₀ j) {ts₀ : ℝ} (hts₀ : 0 < ts₀)
    (hZ₀ : jacobiZ₁ q₀ ts₀ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0,
      (∀ (χ : ℝ) (Q P : ℝ → Fin 3 → Pt) (V : Set ℝ) (T₀ : ℝ), IsOpen V → Ici T₀ ⊆ V →
        NewtonOn 1 (fun _ => 1) Q P V → Q T₀ 0 + Q T₀ 1 + Q T₀ 2 = 0 →
        P T₀ 0 + P T₀ 1 + P T₀ 2 = 0 →
        ‖redVec Q P T₀ - redVec q₀ (negV p₀) ts₀‖ < ρ →
        dir (jacobiZ₁ Q T₀) = Complex.exp (χ * Complex.I) →
        ∃ (Q' P' : ℝ → Fin 3 → Pt) (b : Fin 3 → Pt), IsSolution 1 (fun _ => 1) Q' P' ∧
          (∀ t, T₀ ≤ t → Q' t = Q t ∧ P' t = P t) ∧
          (∀ i, Tendsto (fun t => P' t i) atBot (𝓝 (b i))) ∧ (∀ i j, i ≠ j → b i ≠ b j) ∧
          ∃ lam : ℝ, 0 < lam ∧ ∃ b' : Fin 3 → Pt, ‖b' - b₀‖ < ε ∧
            lam • (-b) = fun i => rot χ (b' i)) ∧
      (∀ (q p : ℝ → Fin 3 → Pt) (L b : Fin 3 → Pt) (ts : ℝ),
        IsEjection 1 (fun _ => 1) q p L b → ∑ i, b i = 0 → 0 < ts → jacobiZ₁ q ts = 1 →
        ‖redVec q (negV p) ts - redVec q₀ (negV p₀) ts₀‖ < ρ → ‖b - b₀‖ < ε) := by
  obtain ⟨δ₁, hδ₁, H1⟩ := backward_limit hej hd hts₀ hε
  obtain ⟨δ₂, hδ₂, H2⟩ := forward_limit hej hd hts₀ hε
  set w₀ := redVec q₀ (negV p₀) ts₀ with hw₀
  have hrec₀ := recon_eq (q := q₀) (p := negV p₀) (t := ts₀) (hej.newtonAt hb hts₀).cm
    (negV_mom hej hb hts₀) (by rw [hZ₀]; exact one_ne_zero)
  rw [hZ₀, ← hw₀] at hrec₀
  obtain ⟨ρ, hρ, Hρ⟩ := recon_close (w₀ := w₀) (z₀ := 1) one_ne_zero (lt_min hδ₁ hδ₂)
  have h11 : ‖(1 : ℂ) - 1‖ < ρ := by rw [sub_self, norm_zero]; exact hρ
  refine ⟨ρ, hρ, ?_, ?_⟩
  · intro χ Q P V T₀ hV hTV hN hcm hmom hred hdir
    -- the first Jacobi vector
    have hZne : jacobiZ₁ Q T₀ ≠ 0 := by
      intro h0
      rw [h0] at hdir
      have : dir 0 = 0 := by unfold dir; simp
      rw [this] at hdir
      exact Complex.exp_ne_zero _ hdir.symm
    obtain ⟨r, hr⟩ : ∃ r, r = ‖jacobiZ₁ Q T₀‖ := ⟨_, rfl⟩
    have hrpos : 0 < r := by rw [hr]; exact norm_pos_iff.2 hZne
    have hZ : jacobiZ₁ Q T₀ = (r : ℂ) * Complex.exp (χ * Complex.I) := by
      rw [← hdir, hr]; exact (abs_mul_dir _).symm
    obtain ⟨μ, hμd⟩ : ∃ μ, μ = (√r)⁻¹ := ⟨_, rfl⟩
    have hμ : 0 < μ := by rw [hμd]; exact inv_pos.2 (Real.sqrt_pos.2 hrpos)
    have hμ2 : μ ^ 2 = r⁻¹ := by rw [hμd, inv_pow, Real.sq_sqrt hrpos.le]
    have hμ0 : μ ≠ 0 := hμ.ne'
    -- the normalized motion
    set Q₁ : ℝ → Fin 3 → Pt := fun t i => μ ^ 2 • rot (-χ) (Q (μ⁻¹ ^ 3 * t) i) with hQ₁
    set P₁ : ℝ → Fin 3 → Pt := fun t i => μ⁻¹ • rot (-χ) (P (μ⁻¹ ^ 3 * t) i) with hP₁
    set T₁ := μ ^ 3 * T₀ with hT₁
    have hT₁e : μ⁻¹ ^ 3 * T₁ = T₀ := by rw [hT₁]; field_simp
    have hN₁ : NewtonOn 1 (fun _ => 1) Q₁ P₁ ((fun t => μ⁻¹ ^ 3 * t) ⁻¹' V) :=
      newtonOn_sim hN (by positivity) (by positivity) (by field_simp) (by field_simp) (-χ)
    have hV₁ : IsOpen ((fun t => μ⁻¹ ^ 3 * t) ⁻¹' V) :=
      hV.preimage (continuous_const.mul continuous_id)
    have hTV₁ : Ici T₁ ⊆ (fun t => μ⁻¹ ^ 3 * t) ⁻¹' V := by
      intro t ht
      apply hTV
      show T₀ ≤ μ⁻¹ ^ 3 * t
      rw [← hT₁e]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    have hred₁ : redVec Q₁ P₁ T₁ = redVec Q P T₀ := by
      have h1 := redVec_scale hμ (μ⁻¹ ^ 3) (fun t i => rot (-χ) (Q t i))
        (fun t i => rot (-χ) (P t i)) T₁
      rw [hT₁e, redVec_rot] at h1
      exact h1
    have hZ₁ : jacobiZ₁ Q₁ T₁ = 1 := by
      have h1 := jacobiZ₁_scale (μ ^ 2) (μ⁻¹ ^ 3) (fun t i => rot (-χ) (Q t i)) T₁
      rw [hT₁e, jacobiZ₁_rot, hZ] at h1
      rw [show jacobiZ₁ Q₁ T₁ = _ from h1]
      have he : Complex.exp (((-χ : ℝ) : ℂ) * Complex.I) * Complex.exp ((χ : ℂ) * Complex.I)
          = 1 := by
        rw [← Complex.exp_add, show ((-χ : ℝ) : ℂ) * Complex.I + (χ : ℂ) * Complex.I = 0 by
          push_cast; ring, Complex.exp_zero]
      calc ((μ ^ 2 : ℝ) : ℂ) * (Complex.exp (((-χ : ℝ) : ℂ) * Complex.I)
            * ((r : ℂ) * Complex.exp ((χ : ℂ) * Complex.I)))
          = ((μ ^ 2 * r : ℝ) : ℂ) * (Complex.exp (((-χ : ℝ) : ℂ) * Complex.I)
            * Complex.exp ((χ : ℂ) * Complex.I)) := by push_cast; ring
        _ = 1 := by rw [he, hμ2, inv_mul_cancel₀ hrpos.ne']; simp
    have hrot0 : ∀ x y z : Pt, x + y + z = 0 → ∀ c : ℝ,
        c • rot (-χ) x + c • rot (-χ) y + c • rot (-χ) z = 0 := by
      intro x y z h c
      have e : c • rot (-χ) x + c • rot (-χ) y + c • rot (-χ) z = c • rotCLM (-χ) (x + y + z) := by
        rw [map_add, map_add, smul_add, smul_add]; rfl
      rw [e, h, map_zero, smul_zero]
    have hcm₁ : Q₁ T₁ 0 + Q₁ T₁ 1 + Q₁ T₁ 2 = 0 := by
      simp only [hQ₁, hT₁e]; exact hrot0 _ _ _ hcm _
    have hmom₁ : P₁ T₁ 0 + P₁ T₁ 1 + P₁ T₁ 2 = 0 := by
      simp only [hP₁, hT₁e]; exact hrot0 _ _ _ hmom _
    have hrec := recon_eq hcm₁ hmom₁ (by rw [hZ₁]; exact one_ne_zero)
    rw [hred₁, hZ₁] at hrec
    obtain ⟨hcQ, hcP⟩ := Hρ (redVec Q P T₀) 1 hred h11
    rw [hrec.1, hrec₀.1] at hcQ
    rw [hrec.2, hrec₀.2] at hcP
    have hcP' : ‖P₁ T₁ + p₀ ts₀‖ < δ₁ := by
      have e : P₁ T₁ + p₀ ts₀ = P₁ T₁ - negV p₀ ts₀ := by
        funext i; simp [negV]
      rw [e]; exact hcP.trans_le (min_le_left _ _)
    obtain ⟨Q₂, P₂, b', hsol₂, hE₂, hlim₂, hb', hd'⟩ := H1 Q₁ P₁ _ T₁ hV₁ hTV₁ hN₁
      (hcQ.trans_le (min_le_left _ _)) hcP'
    -- back to the original scale and orientation
    have hN₃ := newtonOn_sim (newtonOn_of_isSolution hsol₂ univ) (c := μ⁻¹ ^ 2) (u := μ ^ 3)
      (k := μ) (by positivity) (by positivity) (by field_simp) (by field_simp) χ
    rw [preimage_univ] at hN₃
    refine ⟨_, _, fun i => μ • rot χ (-b' i), isSolution_of_newtonOn hN₃, ?_, ?_, ?_,
      μ⁻¹, inv_pos.2 hμ, b', hb', ?_⟩
    · intro t ht
      have ht' : T₁ ≤ μ ^ 3 * t := by
        rw [hT₁]; exact mul_le_mul_of_nonneg_left ht (by positivity)
      obtain ⟨e1, e2⟩ := hE₂ _ ht'
      have hc : μ⁻¹ ^ 3 * (μ ^ 3 * t) = t := by field_simp
      constructor
      · funext i
        show μ⁻¹ ^ 2 • rot χ (Q₂ (μ ^ 3 * t) i) = Q t i
        rw [e1]
        simp only [hQ₁, hc]
        rw [rot_smul, smul_smul, AccumulationFinal.rot_rot_neg]
        rw [show μ⁻¹ ^ 2 * μ ^ 2 = 1 by field_simp, one_smul]
      · funext i
        show μ • rot χ (P₂ (μ ^ 3 * t) i) = P t i
        rw [e2]
        simp only [hP₁, hc]
        rw [rot_smul, smul_smul, AccumulationFinal.rot_rot_neg, mul_inv_cancel₀ hμ0, one_smul]
    · intro i
      have hs : Tendsto (fun t : ℝ => μ ^ 3 * t) atBot atBot :=
        tendsto_id.const_mul_atBot (by positivity)
      have h1 := (((rotCLM χ).continuous.tendsto _).comp ((hlim₂ i).comp hs)).const_smul μ
      exact h1
    · intro i j hij e
      apply hd' i j hij
      have e1 := smul_right_injective Pt hμ0 e
      have e2 := rot_injective χ e1
      exact neg_injective e2
    · funext i
      show μ⁻¹ • -(μ • rot χ (-b' i)) = rot χ (b' i)
      have : rot χ (-b' i) = -rot χ (b' i) := (rotCLM χ).map_neg (b' i)
      simp only [this, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
  · intro q p L b ts hej' hb' hts hZ hred
    have hrec := recon_eq (q := q) (p := negV p) (t := ts) (hej'.newtonAt hb' hts).cm
      (negV_mom hej' hb' hts) (by rw [hZ]; exact one_ne_zero)
    rw [hZ] at hrec
    obtain ⟨hcQ, hcP⟩ := Hρ _ 1 hred h11
    rw [hrec.1, hrec₀.1] at hcQ
    rw [hrec.2, hrec₀.2, negV_sub, norm_neg] at hcP
    have hN : NewtonOn 1 (fun _ => 1) q p (Ioi 0) := fun t ht =>
      ⟨hej'.collisionFree t ht, hej'.velocity t ht, hej'.newton t ht⟩
    obtain ⟨b'', hlim, hb''⟩ := H2 q p 0 ts hts hN (hcQ.trans_le (min_le_right _ _))
      (hcP.trans_le (min_le_right _ _))
    have e : b = b'' := funext fun i => tendsto_nhds_unique (hej'.outgoing i) (hlim i)
    rw [e]; exact hb''

/-! ## The uniform statement -/

/-- The conclusion of SH3 for one stable coordinate `x`, with tolerance `ε` and radius `η`. -/
def Good (ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) (ε η : ℝ) (x : LagrangeFrame.E3) : Prop :=
  ∀ (χ : ℝ) (Q P : ℝ → Fin 3 → Pt) (V : Set ℝ) (T₀ : ℝ),
    IsOpen V → Ici T₀ ⊆ V → NewtonOn 1 (fun _ => 1) Q P V →
    (∃ t₁, T₀ ≤ t₁ ∧ Q t₁ 0 + Q t₁ 1 + Q t₁ 2 = 0 ∧ P t₁ 0 + P t₁ 1 + P t₁ 2 = 0 ∧
      0 < ejEnergy Q P t₁) →
    ‖redVec Q P T₀ - boxPt ΨL x‖ < η →
    dir (jacobiZ₁ Q T₀) = Complex.exp (χ * Complex.I) →
    ∃ (Q' P' : ℝ → Fin 3 → Pt) (b : Fin 3 → Pt), IsSolution 1 (fun _ => 1) Q' P' ∧
      (∀ t, T₀ ≤ t → Q' t = Q t ∧ P' t = P t) ∧
      (∀ i, Tendsto (fun t => P' t i) atBot (𝓝 (b i))) ∧ (∀ i j, i ≠ j → b i ≠ b j) ∧
      ∃ lam : ℝ, 0 < lam ∧ ‖lam • (-b) - Out ΨL x χ‖ ≤ ε

lemma Good.mono {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} {ε η η' : ℝ} {x : LagrangeFrame.E3}
    (hG : Good ΨL ε η x) (h : η' ≤ η) : Good ΨL ε η' x :=
  fun χ Q P V T₀ hV hTV hN ht hred hdir => hG χ Q P V T₀ hV hTV hN ht (hred.trans_le h) hdir

lemma member_zero {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} {x : LagrangeFrame.E3} {χ : ℝ}
    {q p : ℝ → Fin 3 → Pt} (h : IsMember ΨL x χ q p) : ∃ q' p', IsMember ΨL x 0 q' p' := by
  have h' := h.rotate (-χ)
  rw [add_neg_cancel] at h'
  exact ⟨_, _, h'⟩

lemma member_data {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} {x : LagrangeFrame.E3}
    {q p : ℝ → Fin 3 → Pt} (h : IsMember ΨL x 0 q p) :
    ∃ (L b : Fin 3 → Pt) (ts : ℝ), IsEjection 1 (fun _ => 1) q p L b ∧ ∑ i, b i = 0 ∧
      (∀ i j, i ≠ j → b i ≠ b j) ∧ 0 < ts ∧ jacobiZ₁ q ts = 1 ∧
      redVec q (negV p) ts = boxPt ΨL x ∧ Out ΨL x 0 = b := by
  obtain ⟨ψ, b, hej, hb, hd⟩ := h.ejection
  obtain ⟨ts, hts, hred, hZ⟩ := h.entrance
  refine ⟨_, b, ts, hej, hb, hd, hts, ?_, hred, Out_eq h hej⟩
  rw [hZ]; simp

lemma continuousOn_boxPt {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : LBox ℓL LL ρL ΦL ΨL) {Pp : Type} [TopologicalSpace Pp] {Sb : Set Pp}
    {sL : Pp → LagrangeFrame.E3} (hsL : ContinuousOn sL Sb)
    (hadm : ∀ s ∈ Sb, ‖sL s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL) :
    ContinuousOn (fun s => boxPt ΨL (sL s)) Sb := by
  have hLL : 0 ≤ LL := hBL.hL.le
  have hΨ : ContinuousOn ΨL {y | ‖y‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL} := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal LL) fun x hx y hy => ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLL]
    exact hBL.Ψlip x y hx hy
  have h1 : ContinuousOn (fun s => ΨL (sL s)) Sb := hΨ.comp hsL (fun s hs => hadm s hs)
  unfold boxPt
  exact continuousOn_const.add
    (LagrangeFrame.frame.symm.continuous.comp_continuousOn (h1.prodMk hsL))

lemma local_good {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : LBox ℓL LL ρL ΦL ΨL) {Pp : Type} [TopologicalSpace Pp] {Sb : Set Pp}
    {sL : Pp → LagrangeFrame.E3} (hsL : ContinuousOn sL Sb)
    (hmem : ∀ s ∈ Sb, ‖sL s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL ∧
      ∃ (χ : ℝ) (q p : ℝ → Fin 3 → Pt), IsMember ΨL (sL s) χ q p) {ε : ℝ} (hε : 0 < ε) :
    ∀ s₀ ∈ Sb, ∃ t ∈ 𝓝[Sb] s₀, ∃ η > 0, ∀ s ∈ t, s ∈ Sb → Good ΨL ε η (sL s) := by
  intro s₀ hs₀
  have hcont := continuousOn_boxPt hBL hsL (fun s hs => (hmem s hs).1)
  obtain ⟨χ', q', p', hm'⟩ := (hmem s₀ hs₀).2
  obtain ⟨q₀, p₀, hm₀⟩ := member_zero hm'
  obtain ⟨L₀, b₀, ts₀, hej₀, hb₀, hd₀, hts₀, hZ₀, hred₀, -⟩ := member_data hm₀
  obtain ⟨ρ, hρ, H1, H2⟩ := core hej₀ hb₀ hd₀ hts₀ hZ₀ (half_pos hε)
  refine ⟨(fun s => boxPt ΨL (sL s)) ⁻¹' ball (boxPt ΨL (sL s₀)) (ρ / 2),
    hcont s₀ hs₀ (ball_mem_nhds _ (half_pos hρ)), ρ / 2, half_pos hρ, ?_⟩
  intro s hst hs χ Q P V T₀ hV hTV hN ht hred hdir
  obtain ⟨t₁, ht₁, hq, hp, -⟩ := ht
  obtain ⟨hcm, hmom⟩ := cm_mom_at hTV hN ht₁ hq hp
  have hst' : ‖boxPt ΨL (sL s) - boxPt ΨL (sL s₀)‖ < ρ / 2 := by
    have h0 : boxPt ΨL (sL s) ∈ ball (boxPt ΨL (sL s₀)) (ρ / 2) := hst
    have h1 := mem_ball.mp h0
    rwa [dist_eq_norm] at h1
  have hred' : ‖redVec Q P T₀ - redVec q₀ (negV p₀) ts₀‖ < ρ := by
    rw [hred₀]
    calc ‖redVec Q P T₀ - boxPt ΨL (sL s₀)‖
        ≤ ‖redVec Q P T₀ - boxPt ΨL (sL s)‖ + ‖boxPt ΨL (sL s) - boxPt ΨL (sL s₀)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ρ / 2 + ρ / 2 := add_lt_add hred hst'
      _ = ρ := by ring
  obtain ⟨Q', P', b, hsol, hE, hlim, hd, lam, hlam, b', hb', hlb⟩ :=
    H1 χ Q P V T₀ hV hTV hN hcm hmom hred' hdir
  obtain ⟨χ'', q'', p'', hm''⟩ := (hmem s hs).2
  obtain ⟨q, p, hm⟩ := member_zero hm''
  obtain ⟨L, bm, ts, hej, hbm, -, hts, hZ, hredm, hOut⟩ := member_data hm
  have hbm' : ‖bm - b₀‖ < ε / 2 := H2 q p L bm ts hej hbm hts hZ
    (by rw [hredm, hred₀]; exact hst'.trans (half_lt_self hρ))
  have hOχ : Out ΨL (sL s) χ = fun i => rot χ (bm i) := by
    have h1 := Out_rotate hm χ
    rw [zero_add, hOut] at h1
    exact h1
  refine ⟨Q', P', b, hsol, hE, hlim, hd, lam, hlam, ?_⟩
  rw [hlb, hOχ]
  have e : (fun i => rot χ (b' i)) - (fun i => rot χ (bm i)) = fun i => rot χ ((b' - bm) i) := by
    funext i
    simp only [Pi.sub_apply, rot_sub]
  rw [e, AccumulationFinal.pi_norm_rot]
  have e2 : b' - bm = (b' - b₀) - (bm - b₀) := by abel
  rw [e2]
  linarith [norm_sub_le (b' - b₀) (bm - b₀)]

/-- **SH3.** -/
theorem phys : MatchingSpine.PhysStatement := by
  intro ℓL LL ρL ΦL ΨL hBL Pp _ Sb sL hSb hsL hmem ε hε
  obtain ⟨η, hη, H⟩ : ∃ η > 0, ∀ s ∈ Sb, s ∈ Sb → Good ΨL ε η (sL s) := by
    refine hSb.induction_on (p := fun t => ∃ η > 0, ∀ s ∈ t, s ∈ Sb → Good ΨL ε η (sL s))
      ⟨1, one_pos, fun s hs => hs.elim⟩ ?_ ?_ (local_good hBL hsL hmem hε)
    · intro s t hst ht
      obtain ⟨η, hη, h⟩ := ht
      exact ⟨η, hη, fun x hx hxS => h x (hst hx) hxS⟩
    · intro s t hs ht
      obtain ⟨η₁, h1, H1⟩ := hs
      obtain ⟨η₂, h2, H2⟩ := ht
      refine ⟨min η₁ η₂, lt_min h1 h2, fun x hx hxS => ?_⟩
      rcases hx with hx | hx
      · exact (H1 x hx hxS).mono (min_le_left _ _)
      · exact (H2 x hx hxS).mono (min_le_right _ _)
  exact ⟨η, hη, fun s hs => H s hs hs⟩

end

end CollinearScattering.ShadowPhys
