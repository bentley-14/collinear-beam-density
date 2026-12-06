/-
The collision side of the family: a box point and an angle give a motion that ends (in the
past) in a Lagrange triple collision.

* `exists_newton_explicit'`: `GlobalGluing.exists_newton_explicit`, also with the derivative of
  the physical time `T' = bigR`.
* `exists_preimage`, `tendsto_of_time`: the physical time is a homeomorphism onto its image, and
  limits as `τ → -∞` become limits at the left end of the image.
* `re_integral_le`, `norm_jacobiAlong_le`: along a reduced orbit approaching `revLin Lminus`
  exponentially as `τ → -∞`, `|Z₁(τ)| ≤ |c| exp (K / κ) exp (√6 τ)`.
* `exists_collision`: the reconstruction along such an orbit lives on `(Tm, Tb)` with `Tm < 0`
  finite, the bodies tend to `0` and `ζ` tends to `-i` at `Tm`.
-/
import CollinearScattering.CollisionOrbit
import CollinearScattering.OutgoingC1
import CollinearScattering.ShapeLimit

open Filter Topology Set

namespace CollinearScattering.CollisionMember

open Reduced GlobalGluing LagrangeEjection

noncomputable section

/-- `GlobalGluing.exists_newton_explicit`, also with the derivative of the time. -/
theorem exists_newton_explicit' {y : ℝ → Fin 6 → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hconv : Convex ℝ J) {τ₁ : ℝ} (hτ₁ : τ₁ ∈ J)
    (hy : ∀ τ ∈ J, HasDerivAt y (fieldVec (y τ)) τ)
    (hreg : ∀ τ ∈ J, (State.ofVec (y τ)).Regular) {Z₁ : ℝ → ℂ}
    (hZ : ∀ τ ∈ J, Z₁ τ ≠ 0 ∧ HasDerivAt Z₁ ((State.ofVec (y τ)).β₁ * Z₁ τ) τ) :
    ∃ (T : ℝ → ℝ) (q p : ℝ → Fin 3 → Pt), StrictMonoOn T J ∧ T τ₁ = 0 ∧ ContinuousOn T J ∧
      (∀ τ ∈ J, NewtonAt q p (T τ)) ∧
      (∀ τ ∈ J, redVec q p (T τ) = y τ) ∧
      (∀ τ ∈ J, q (T τ) = reconQ (y τ) (Z₁ τ) ∧ p (T τ) = reconP (y τ) (Z₁ τ)) ∧
      (∀ τ ∈ J, jacobiZ₁ q (T τ) = Z₁ τ) ∧
      (∀ τ ∈ J, HasDerivAt T (bigR (jacobiZ₁ q (T τ)) (jacobiZ₂ q (T τ))) τ) := by
  obtain ⟨Z₂, V₁, V₂, hall⟩ := exists_jacobi_explicit hy hreg hZ
  have hRc : ContinuousOn (fun τ => bigR (Z₁ τ) (Z₂ τ)) J := fun τ hτ => by
    obtain ⟨-, hZ₁, hZ₂, -, -, -, -⟩ := hall τ hτ
    exact (hasDerivAt_bigR (V₁ := fun u => ((bigR (Z₁ u) (Z₂ u) : ℝ) : ℂ) * V₁ u)
      (V₂ := fun u => ((bigR (Z₁ u) (Z₂ u) : ℝ) : ℂ) * V₂ u) hZ₁ hZ₂
      (hZ τ hτ).1).continuousAt.continuousWithinAt
  have hRpos : ∀ τ ∈ J, 0 < bigR (Z₁ τ) (Z₂ τ) := fun τ hτ => bigR_pos _ (hZ τ hτ).1
  obtain ⟨T, g, hmono, hT0, hTd, hg, hgd⟩ := exists_time_and_inverse hJ hconv hτ₁ hRc hRpos
  have eZ₁ : ∀ τ ∈ J, jacobiZ₁ (fun u => bodies (Z₁ (g u)) (Z₂ (g u))) (T τ) = Z₁ τ :=
    fun τ hτ => (jacobiZ₁_bodies (fun s => Z₁ (g s)) (fun s => Z₂ (g s)) (T τ)).trans
      (congrArg Z₁ (hg τ hτ))
  have eZ₂ : ∀ τ ∈ J, jacobiZ₂ (fun u => bodies (Z₁ (g u)) (Z₂ (g u))) (T τ) = Z₂ τ :=
    fun τ hτ => (jacobiZ₂_bodies (fun s => Z₁ (g s)) (fun s => Z₂ (g s)) (T τ)).trans
      (congrArg Z₂ (hg τ hτ))
  have eV₁ : ∀ τ ∈ J, jacobiZ₁ (fun u => bodies (V₁ (g u)) (V₂ (g u))) (T τ) = V₁ τ :=
    fun τ hτ => (jacobiZ₁_bodies (fun s => V₁ (g s)) (fun s => V₂ (g s)) (T τ)).trans
      (congrArg V₁ (hg τ hτ))
  have eV₂ : ∀ τ ∈ J, jacobiZ₂ (fun u => bodies (V₁ (g u)) (V₂ (g u))) (T τ) = V₂ τ :=
    fun τ hτ => (jacobiZ₂_bodies (fun s => V₁ (g s)) (fun s => V₂ (g s)) (T τ)).trans
      (congrArg V₂ (hg τ hτ))
  refine ⟨T, fun u => bodies (Z₁ (g u)) (Z₂ (g u)), fun u => bodies (V₁ (g u)) (V₂ (g u)),
    hmono, hT0, fun τ hτ => (hTd τ hτ).continuousAt.continuousWithinAt, fun τ hτ => ?_,
    fun τ hτ => ?_, fun τ hτ => ?_, eZ₁, fun τ hτ => ?_⟩
  · obtain ⟨htv, hZ₁d, hZ₂d, hV₁d, hV₂d, -, -⟩ := hall τ hτ
    have h0 := (hZ τ hτ).1
    have hg' := hg τ hτ
    have hRne := (hRpos τ hτ).ne'
    have hS : (toState (Z₁ τ) (Z₂ τ) (V₁ τ) (V₂ τ)).Regular := by
      have e : State.ofVec (y τ) = toState (Z₁ τ) (Z₂ τ) (V₁ τ) (V₂ τ) := by
        rw [← htv]; rfl
      rw [← e]
      exact hreg τ hτ
    have hA := A_ne_zero_of_regular h0 hS
    have hB := B_ne_zero_of_regular h0 hS
    have d1 : HasDerivAt (fun s => Z₁ (g s)) (V₁ τ) (T τ) :=
      hasDerivAt_comp_inverse hRne hg' hZ₁d (hgd τ hτ)
    have d2 : HasDerivAt (fun s => Z₂ (g s)) (V₂ τ) (T τ) :=
      hasDerivAt_comp_inverse hRne hg' hZ₂d (hgd τ hτ)
    have d3 : HasDerivAt (fun s => V₁ (g s)) (jacobiForce₁ (Z₁ τ) (Z₂ τ)) (T τ) :=
      hasDerivAt_comp_inverse hRne hg' hV₁d (hgd τ hτ)
    have d4 : HasDerivAt (fun s => V₂ (g s)) (jacobiForce₂ (Z₁ τ) (Z₂ τ)) (T τ) :=
      hasDerivAt_comp_inverse hRne hg' hV₂d (hgd τ hτ)
    refine ⟨?_, fun i => ?_, fun i => ?_, bodies_cm _ _⟩
    · show ∀ i j, i ≠ j →
        bodies (Z₁ (g (T τ))) (Z₂ (g (T τ))) i ≠ bodies (Z₁ (g (T τ))) (Z₂ (g (T τ))) j
      rw [hg']
      exact bodies_free h0 hA hB
    · show HasDerivAt (fun s => bodies (Z₁ (g s)) (Z₂ (g s)) i)
        (bodies (V₁ (g (T τ))) (V₂ (g (T τ))) i) (T τ)
      rw [hg']
      exact hasDerivAt_bodies d1 d2 i
    · show HasDerivAt (fun s => bodies (V₁ (g s)) (V₂ (g s)) i)
        (accel 1 (fun _ => 1) (bodies (Z₁ (g (T τ))) (Z₂ (g (T τ)))) i) (T τ)
      rw [hg', ← bodies_force]
      exact hasDerivAt_bodies d3 d4 i
  · unfold redVec
    rw [eZ₁ τ hτ, eZ₂ τ hτ, eV₁ τ hτ, eV₂ τ hτ]
    exact (hall τ hτ).1
  · show bodies (Z₁ (g (T τ))) (Z₂ (g (T τ))) = _ ∧ bodies (V₁ (g (T τ))) (V₂ (g (T τ))) = _
    rw [hg τ hτ]
    exact ⟨(hall τ hτ).2.2.2.2.2.1, (hall τ hτ).2.2.2.2.2.2⟩
  · rw [eZ₁ τ hτ, eZ₂ τ hτ]
    exact hTd τ hτ

/-! ## The physical time -/

lemma exists_preimage {T : ℝ → ℝ} {η Tm : ℝ} (hc : ContinuousOn T (Iio η))
    (hlim : Tendsto T atBot (𝓝 Tm)) {b u : ℝ} (hb : b < η) (hu1 : Tm < u) (hu2 : u ≤ T b) :
    ∃ τ ≤ b, T τ = u := by
  obtain ⟨τ₀, hτ₀u, hτ₀b⟩ :=
    ((hlim.eventually (gt_mem_nhds hu1)).and (eventually_le_atBot b)).exists
  obtain ⟨τ, hτ, hτu⟩ := intermediate_value_Icc hτ₀b
    (hc.mono fun x hx => lt_of_le_of_lt hx.2 hb) ⟨hτ₀u.le, hu2⟩
  exact ⟨τ, hτ.2, hτu⟩

lemma le_of_lim {T : ℝ → ℝ} {η Tm : ℝ} (hmono : StrictMonoOn T (Iio η))
    (hlim : Tendsto T atBot (𝓝 Tm)) {b : ℝ} (hb : b < η) : Tm ≤ T b :=
  le_of_tendsto hlim (eventually_atBot.2 ⟨b, fun x hx =>
    hmono.monotoneOn (show x < η by linarith) hb hx⟩)

lemma lt_of_lim {T : ℝ → ℝ} {η Tm : ℝ} (hmono : StrictMonoOn T (Iio η))
    (hlim : Tendsto T atBot (𝓝 Tm)) {b : ℝ} (hb : b < η) : Tm < T b :=
  (le_of_lim hmono hlim (show b - 1 < η by linarith)).trans_lt
    (hmono (show b - 1 < η by linarith) hb (by linarith))

lemma tendsto_of_time {T : ℝ → ℝ} {η Tm : ℝ} (hη : 0 < η) (hc : ContinuousOn T (Iio η))
    (hmono : StrictMonoOn T (Iio η)) (hlim : Tendsto T atBot (𝓝 Tm))
    {E : Type*} [TopologicalSpace E] {F : ℝ → E} {L : E}
    (hF : Tendsto (fun τ => F (T τ)) atBot (𝓝 L)) : Tendsto F (𝓝[>] Tm) (𝓝 L) := by
  rw [tendsto_def] at hF ⊢
  intro V hV
  obtain ⟨b₀, hb₀⟩ := mem_atBot_sets.1 (hF V hV)
  have hbJ : min b₀ 0 < η := lt_of_le_of_lt (min_le_right _ _) hη
  filter_upwards [Ioo_mem_nhdsGT (lt_of_lim hmono hlim hbJ)] with t ht
  obtain ⟨τ, hτb, hτ⟩ := exists_preimage hc hlim hbJ ht.1 ht.2.le
  have h2 : F (T τ) ∈ V := hb₀ τ (hτb.trans (min_le_left _ _))
  rw [hτ] at h2
  exact h2

/-! ## The size of the first Jacobi vector -/

/-- The Lagrange ejection point in vector form. -/
abbrev Ep : Fin 6 → ℝ := revLin Lminus.toVec

lemma Ep0 : Ep 0 = 0 := by
  show revSign 0 * Lminus.toVec 0 = 0; simp [revSign, Lminus, State.toVec]
lemma Ep1 : Ep 1 = -1 := by
  show revSign 1 * Lminus.toVec 1 = -1; simp [revSign, Lminus, State.toVec]
lemma Ep2 : Ep 2 = √6 := by
  show revSign 2 * Lminus.toVec 2 = √6; simp [revSign, Lminus, State.toVec]

lemma zeta_Ep : (⟨Ep 0, Ep 1⟩ : ℂ) = -Complex.I := by
  apply Complex.ext <;> simp [Ep0, Ep1]

lemma re_integral_le {ye : ℝ → Fin 6 → ℝ} {η K κ : ℝ} (hη : 0 < η) (hκ : 0 < κ) (hK : 0 ≤ K)
    (hy : ∀ τ ∈ Iio η, HasDerivAt ye (fieldVec (ye τ)) τ)
    (hnear : ∀ τ ≤ 0, ‖ye τ - Ep‖ ≤ K * Real.exp (κ * τ)) {τ : ℝ} (hτ : τ ≤ 0) :
    (∫ σ in (0 : ℝ)..τ, (State.ofVec (ye σ)).β₁).re ≤ √6 * τ + K / κ := by
  have hJ : IsOpen (Iio η) := isOpen_Iio
  have hconv : Convex ℝ (Iio η) := convex_Iio η
  have h0 : (0 : ℝ) ∈ Iio η := hη
  have hβ : ContinuousOn (fun σ => (State.ofVec (ye σ)).β₁) (Iio η) := fun σ hσ =>
    (hasDerivAt_complex_of_vec (hy σ hσ)).2.1.continuousAt.continuousWithinAt
  have hint : ∀ t ∈ Iio η, IntervalIntegrable (fun σ => (State.ofVec (ye σ)).β₁)
      MeasureTheory.volume 0 t :=
    fun t ht => (hβ.mono (hconv.ordConnected.uIcc_subset h0 ht)).intervalIntegrable
  have hderiv : ∀ t ∈ Iio η, HasDerivAt (fun t => ∫ σ in (0 : ℝ)..t, (State.ofVec (ye σ)).β₁)
      ((State.ofVec (ye t)).β₁) t :=
    fun t ht => (intervalIntegral.integral_hasStrictDerivAt_right (hint t ht)
      (hβ.stronglyMeasurableAtFilter hJ t ht) (hβ.continuousAt (hJ.mem_nhds ht))).hasDerivAt
  have hfd : ∀ t ∈ Iio η, HasDerivAt
      (fun t => (∫ σ in (0 : ℝ)..t, (State.ofVec (ye σ)).β₁).re - √6 * t)
      ((State.ofVec (ye t)).β₁.re - √6) t := by
    intro t ht
    have h1 : HasDerivAt (fun x => (∫ σ in (0 : ℝ)..x, (State.ofVec (ye σ)).β₁).re)
        ((State.ofVec (ye t)).β₁.re) t := by
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
    exact (h1.sub ((hasDerivAt_id t).const_mul √6)).congr_deriv (by ring)
  have key := CollinearScattering.norm_sub_le_of_norm_deriv_le
    (f := fun t => (∫ σ in (0 : ℝ)..t, (State.ofVec (ye σ)).β₁).re - √6 * t)
    (f' := fun t => (State.ofVec (ye t)).β₁.re - √6)
    (B := fun x => K / κ * Real.exp (κ * x)) (B' := fun x => K * Real.exp (κ * x)) hτ
    (fun x hx => hfd x (lt_of_le_of_lt hx.2 hη))
    (fun x _ => by
      have := (((hasDerivAt_id x).const_mul κ).exp).const_mul (K / κ)
      refine this.congr_deriv ?_
      simp only [id, mul_one]
      field_simp)
    (fun x hx => by
      have e : (State.ofVec (ye x)).β₁.re - √6 = (ye x - Ep) 2 := by
        rw [Pi.sub_apply, Ep2]; rfl
      rw [e]
      exact (norm_le_pi_norm (ye x - Ep) 2).trans (hnear x hx.2))
  simp only [intervalIntegral.integral_same, Complex.zero_re, mul_zero, sub_zero, zero_sub,
    norm_neg, Real.norm_eq_abs, Real.exp_zero, mul_one] at key
  have h3 := le_abs_self ((∫ σ in (0 : ℝ)..τ, (State.ofVec (ye σ)).β₁).re - √6 * τ)
  have h4 : 0 ≤ K / κ * Real.exp (κ * τ) := by positivity
  linarith

lemma norm_jacobiAlong_le {ye : ℝ → Fin 6 → ℝ} {η K κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hK : 0 ≤ K) (hy : ∀ τ ∈ Iio η, HasDerivAt ye (fieldVec (ye τ)) τ)
    (hnear : ∀ τ ≤ 0, ‖ye τ - Ep‖ ≤ K * Real.exp (κ * τ)) (c : ℂ) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖jacobiAlong ye 0 c τ‖ ≤ ‖c‖ * Real.exp (K / κ) * Real.exp (√6 * τ) := by
  unfold jacobiAlong
  rw [norm_mul, Complex.norm_exp]
  have h := re_integral_le hη hκ hK hy hnear hτ
  have h2 : Real.exp ((∫ σ in (0 : ℝ)..τ, (State.ofVec (ye σ)).β₁).re)
      ≤ Real.exp (K / κ) * Real.exp (√6 * τ) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  calc _ ≤ ‖c‖ * (Real.exp (K / κ) * Real.exp (√6 * τ)) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := by ring

lemma size_le (z₁ z₂ : ℂ) : size z₁ z₂ ≤ ‖z₁‖ + ‖z₂‖ := by
  unfold size inertia
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  calc √(‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) ≤ √((‖z₁‖ + ‖z₂‖) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [norm_nonneg z₁, norm_nonneg z₂])
    _ = _ := Real.sqrt_sq (by positivity)

lemma bigR_le_of {z₁ z₂ : ℂ} {S : ℝ} (h : size z₁ z₂ ≤ S) : bigR z₁ z₂ ≤ S * √S := by
  unfold bigR
  have h0 : 0 ≤ size z₁ z₂ := Real.sqrt_nonneg _
  exact mul_le_mul h (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) (h0.trans h)

lemma tendsto_exp_bound {K κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun τ => K * Real.exp (κ * τ)) atBot (𝓝 0) := by
  have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ)).const_mul K
  rw [mul_zero] at this
  exact this

/-! ## The collision -/

/-- **The reconstruction along an orbit that leaves the Lagrange ejection point.** -/
theorem exists_collision {ye : ℝ → Fin 6 → ℝ} {η K κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hK : 0 ≤ K)
    (hy : ∀ τ < η, HasDerivAt ye (fieldVec (ye τ)) τ ∧ (State.ofVec (ye τ)).Regular)
    (hnear : ∀ τ ≤ 0, ‖ye τ - Ep‖ ≤ K * Real.exp (κ * τ)) {c : ℂ} (hc : c ≠ 0) :
    ∃ (Tm Tb : ℝ) (Q P : ℝ → Fin 3 → Pt), Tm < 0 ∧ 0 < Tb ∧
      (∀ t ∈ Ioo Tm Tb, NewtonAt Q P t ∧ P t 0 + P t 1 + P t 2 = 0) ∧
      Q 0 = reconQ (ye 0) c ∧ P 0 = reconP (ye 0) c ∧ redVec Q P 0 = ye 0 ∧
      jacobiZ₁ Q 0 = c ∧
      (∀ i, Tendsto (fun t => Q t i) (𝓝[>] Tm) (𝓝 0)) ∧
      Tendsto (fun t => jacobiZ₂ Q t / jacobiZ₁ Q t) (𝓝[>] Tm) (𝓝 (-Complex.I)) ∧
      ∃ T : ℝ → ℝ, StrictMonoOn T (Iio η) ∧ T 0 = 0 ∧ Tendsto T atBot (𝓝 Tm) ∧
        (∀ τ < η, HasDerivAt T (bigR (jacobiAlong ye 0 c τ)
          ((State.ofVec (ye τ)).ζ * jacobiAlong ye 0 c τ)) τ) ∧
        (∀ τ < η, Q (T τ) = reconQ (ye τ) (jacobiAlong ye 0 c τ) ∧
          P (T τ) = reconP (ye τ) (jacobiAlong ye 0 c τ)) ∧ Tb = T (η / 2) := by
  have hJ : IsOpen (Iio η) := isOpen_Iio
  have hconv : Convex ℝ (Iio η) := convex_Iio η
  have h0J : (0 : ℝ) ∈ Iio η := hη
  have hyJ : ∀ τ ∈ Iio η, HasDerivAt ye (fieldVec (ye τ)) τ := fun τ hτ => (hy τ hτ).1
  have hregJ : ∀ τ ∈ Iio η, (State.ofVec (ye τ)).Regular := fun τ hτ => (hy τ hτ).2
  have hZspec := jacobiAlong_spec hJ hconv h0J hyJ hc
  obtain ⟨T, Q, P, hmono, hT0, hTc, hN, hred, hrec, hZ, hTd⟩ :=
    exists_newton_explicit' hJ hconv h0J hyJ hregJ hZspec
  have hratio : ∀ τ ∈ Iio η,
      jacobiZ₂ Q (T τ) / jacobiZ₁ Q (T τ) = (State.ofVec (ye τ)).ζ := by
    intro τ hτ
    rw [← hred τ hτ]
    rfl
  have hZ2 : ∀ τ ∈ Iio η,
      jacobiZ₂ Q (T τ) = (State.ofVec (ye τ)).ζ * jacobiAlong ye 0 c τ := by
    intro τ hτ
    rw [← hratio τ hτ, hZ τ hτ, div_mul_cancel₀ _ (hZspec τ hτ).1]
  have hJle : ∀ τ : ℝ, τ ≤ 0 → τ ∈ Iio η := fun τ hτ => show τ < η by linarith
  -- bounds
  set A := ‖c‖ * Real.exp (K / κ) with hA
  have hA0 : 0 ≤ A := by positivity
  have hZb : ∀ τ ≤ 0, ‖jacobiAlong ye 0 c τ‖ ≤ A * Real.exp (√6 * τ) :=
    fun τ hτ => norm_jacobiAlong_le hη hκ hK hyJ hnear c hτ
  have hζb : ∀ τ ≤ 0, ‖(State.ofVec (ye τ)).ζ‖ ≤ 2 * K + 1 := by
    intro τ hτ
    have hb := hnear τ hτ
    have hexp : K * Real.exp (κ * τ) ≤ K :=
      mul_le_of_le_one_right hK (Real.exp_le_one_iff.2 (by nlinarith))
    have h0 : |ye τ 0| ≤ K := by
      have := (norm_le_pi_norm (ye τ - Ep) 0).trans hb
      rw [Pi.sub_apply, Ep0, sub_zero, Real.norm_eq_abs] at this
      linarith
    have h1 : |ye τ 1| ≤ K + 1 := by
      have := (norm_le_pi_norm (ye τ - Ep) 1).trans hb
      rw [Pi.sub_apply, Ep1, Real.norm_eq_abs] at this
      have h' := abs_sub_abs_le_abs_sub (ye τ 1) (-1)
      rw [abs_neg, abs_one] at h'
      linarith
    calc ‖(State.ofVec (ye τ)).ζ‖ ≤ |(State.ofVec (ye τ)).ζ.re| + |(State.ofVec (ye τ)).ζ.im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |ye τ 0| + |ye τ 1| := rfl
      _ ≤ 2 * K + 1 := by linarith
  set S0 := (1 + (2 * K + 1)) * A with hS0
  have hS00 : 0 ≤ S0 := by positivity
  set C := S0 * √S0 with hC
  have hC0 : 0 ≤ C := by positivity
  have hRb : ∀ τ ≤ 0, bigR (jacobiZ₁ Q (T τ)) (jacobiZ₂ Q (T τ)) ≤ C * Real.exp (√6 * τ) := by
    intro τ hτ
    rw [hZ τ (hJle τ hτ), hZ2 τ (hJle τ hτ)]
    have he1 : Real.exp (√6 * τ) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ √6 := Real.sqrt_nonneg _
      nlinarith)
    have hs : size (jacobiAlong ye 0 c τ) ((State.ofVec (ye τ)).ζ * jacobiAlong ye 0 c τ)
        ≤ S0 * Real.exp (√6 * τ) := by
      refine (size_le _ _).trans ?_
      rw [norm_mul]
      have h1 := hZb τ hτ
      have h2 := hζb τ hτ
      have h3 : ‖(State.ofVec (ye τ)).ζ‖ * ‖jacobiAlong ye 0 c τ‖
          ≤ (2 * K + 1) * ‖jacobiAlong ye 0 c τ‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      calc _ ≤ (1 + (2 * K + 1)) * ‖jacobiAlong ye 0 c τ‖ := by linarith
        _ ≤ (1 + (2 * K + 1)) * (A * Real.exp (√6 * τ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by rw [hS0]; ring
    refine (bigR_le_of hs).trans ?_
    have h4 : √(S0 * Real.exp (√6 * τ)) ≤ √S0 :=
      Real.sqrt_le_sqrt (mul_le_of_le_one_right hS00 he1)
    calc S0 * Real.exp (√6 * τ) * √(S0 * Real.exp (√6 * τ))
        ≤ S0 * Real.exp (√6 * τ) * √S0 :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by rw [hC]; ring
  have h6 : 0 < √6 := by positivity
  have hTlow : ∀ τ ≤ 0, -(C / √6) ≤ T τ := by
    intro τ hτ
    have key := CollinearScattering.norm_sub_le_of_norm_deriv_le (f := T)
      (f' := fun τ => bigR (jacobiZ₁ Q (T τ)) (jacobiZ₂ Q (T τ)))
      (B := fun x => C / √6 * Real.exp (√6 * x)) (B' := fun x => C * Real.exp (√6 * x)) hτ
      (fun x hx => hTd x (hJle x hx.2))
      (fun x _ => by
        have := (((hasDerivAt_id x).const_mul √6).exp).const_mul (C / √6)
        refine this.congr_deriv ?_
        simp only [id, mul_one]
        field_simp)
      (fun x hx => by
        have h0 : 0 ≤ bigR (jacobiZ₁ Q (T x)) (jacobiZ₂ Q (T x)) := by
          unfold bigR size; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact hRb x hx.2)
    simp only [hT0, Real.norm_eq_abs, mul_zero, Real.exp_zero, mul_one] at key
    have h1 := le_abs_self (0 - T τ)
    have h2 : 0 ≤ C / √6 * Real.exp (√6 * τ) := by positivity
    linarith
  -- the limit of the time
  have hfm : Monotone (fun τ => T (min τ 0)) := fun a b hab =>
    hmono.monotoneOn (hJle _ (min_le_right _ _)) (hJle _ (min_le_right _ _))
      (min_le_min_right 0 hab)
  have hbdd : BddBelow (range fun τ => T (min τ 0)) :=
    ⟨-(C / √6), by rintro _ ⟨τ, rfl⟩; exact hTlow _ (min_le_right _ _)⟩
  set Tm := ⨅ τ, T (min τ 0) with hTm
  have hlim : Tendsto T atBot (𝓝 Tm) := by
    refine (tendsto_atBot_ciInf hfm hbdd).congr' ?_
    filter_upwards [eventually_le_atBot 0] with τ hτ
    rw [min_eq_left hτ]
  have hTm0 : Tm < 0 := by
    have := lt_of_lim hmono hlim h0J
    rwa [hT0] at this
  have hTb : 0 < T (η / 2) := by
    rw [← hT0]; exact hmono h0J (show η / 2 < η by linarith) (by linarith)
  -- limits as `τ → -∞`
  have hyl : Tendsto ye atBot (𝓝 Ep) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) (eventually_atBot.2 ⟨0, hnear⟩) (tendsto_exp_bound hκ))
  have hZl : Tendsto (jacobiAlong ye 0 c) atBot (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) (eventually_atBot.2 ⟨0, hZb⟩) (tendsto_exp_bound h6))
  have hζl : Tendsto (fun τ => (State.ofVec (ye τ)).ζ) atBot (𝓝 (-Complex.I)) := by
    have := ((continuous_mk 0 1).tendsto Ep).comp hyl
    rw [zeta_Ep] at this
    exact this
  refine ⟨Tm, T (η / 2), Q, P, hTm0, hTb, fun t ht => ?_, ?_, ?_, ?_, ?_, fun i => ?_, ?_,
    T, hmono, hT0, hlim, fun τ hτ => ?_, fun τ hτ => hrec τ hτ, rfl⟩
  · obtain ⟨τ, hτb, rfl⟩ := exists_preimage hTc hlim (show η / 2 < η by linarith) ht.1 ht.2.le
    have hτJ : τ ∈ Iio η := show τ < η by linarith
    refine ⟨hN τ hτJ, ?_⟩
    rw [(hrec τ hτJ).2]
    exact bodies_cm _ _
  · have := (hrec 0 h0J).1
    rwa [hT0, jacobiAlong_self] at this
  · have := (hrec 0 h0J).2
    rwa [hT0, jacobiAlong_self] at this
  · have := hred 0 h0J
    rwa [hT0] at this
  · have := hZ 0 h0J
    rwa [hT0, jacobiAlong_self] at this
  · refine tendsto_of_time hη hTc hmono hlim ?_
    have hb := ((continuous_bodies i).tendsto _).comp (hZl.prodMk_nhds (hζl.mul hZl))
    have e0 : bodies 0 (-Complex.I * 0) i = 0 := by simp [bodies]
    rw [e0] at hb
    refine hb.congr' ?_
    filter_upwards [eventually_le_atBot 0] with τ hτ
    exact (congrFun (hrec τ (hJle τ hτ)).1 i).symm
  · refine tendsto_of_time hη hTc hmono hlim ?_
    refine hζl.congr' ?_
    filter_upwards [eventually_le_atBot 0] with τ hτ
    exact (hratio τ (hJle τ hτ)).symm
  · have := hTd τ hτ
    rwa [hZ τ hτ, hZ2 τ hτ] at this

end

end CollinearScattering.CollisionMember
