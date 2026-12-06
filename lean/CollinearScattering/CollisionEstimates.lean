/-
Estimates near the collision, uniform along the family.

Along a reduced orbit `ye` with `‖ye τ - Ep‖ ≤ K exp (κ τ)` for `τ ≤ 0` and the first Jacobi
vector `Z = exp (i χ) exp (∫₀^τ β₁)`:

* `re_Ib_bound`: `|Re ∫₀^τ β₁ - √6 τ| ≤ K / κ`, so `|Z| ≍ exp (√6 τ)`;
* `norm_Ib_sub`: two orbits `d exp (κ τ)` apart have `|∫₀^τ β₁ - ∫₀^τ β₁'| ≤ 2 d / κ`;
* `xsqrt_sub`, `size_sub`: Lipschitz bounds for `bigR = size^(3/2)`;
* `tt_upper`, `tt_lower`, `tt_sub`: a physical time `tt` with `tt' ≍ exp (λ τ)` and `tt → 0`
  at `-∞` is `≍ exp (λ τ)`, and two of them differ by `O(exp (λ τ))`.
-/
import CollinearScattering.CollisionFamily

open Filter Topology Set Metric

namespace CollinearScattering.CollisionEstimates

open Reduced GlobalGluing LagrangeEjection EjectionFamily FullImage CollisionOrbit
  CollisionMember CollisionFamily

noncomputable section

/-- `∫₀^τ β₁`. -/
def Ib (ye : ℝ → Fin 6 → ℝ) (τ : ℝ) : ℂ := ∫ σ in (0 : ℝ)..τ, (State.ofVec (ye σ)).β₁

lemma jacobiAlong_eq (ye : ℝ → Fin 6 → ℝ) (c : ℂ) (τ : ℝ) :
    jacobiAlong ye 0 c τ = c * Complex.exp (Ib ye τ) := rfl

lemma continuous_β₁ {ye : ℝ → Fin 6 → ℝ} (hc : Continuous ye) :
    Continuous fun σ => (State.ofVec (ye σ)).β₁ := (continuous_mk 2 3).comp hc

lemma continuous_ζ {ye : ℝ → Fin 6 → ℝ} (hc : Continuous ye) :
    Continuous fun σ => (State.ofVec (ye σ)).ζ := (continuous_mk 0 1).comp hc

lemma hasDerivAt_Ib {ye : ℝ → Fin 6 → ℝ} (hc : Continuous ye) (t : ℝ) :
    HasDerivAt (Ib ye) ((State.ofVec (ye t)).β₁) t :=
  ((continuous_β₁ hc).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma Ib_zero (ye : ℝ → Fin 6 → ℝ) : Ib ye 0 = 0 := intervalIntegral.integral_same

lemma norm_mk_le (w : Fin 6 → ℝ) (k l : Fin 6) : ‖(⟨w k, w l⟩ : ℂ)‖ ≤ 2 * ‖w‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := norm_le_pi_norm w k
  have h2 := norm_le_pi_norm w l
  rw [Real.norm_eq_abs] at h1 h2
  show |w k| + |w l| ≤ _
  linarith

lemma mk_sub (w w' : Fin 6 → ℝ) (k l : Fin 6) :
    (⟨w k, w l⟩ : ℂ) - ⟨w' k, w' l⟩ = ⟨(w - w') k, (w - w') l⟩ := by
  apply Complex.ext <;> simp

lemma hasDerivAt_expB (k lam x : ℝ) (hlam : 0 < lam) :
    HasDerivAt (fun x => k / lam * Real.exp (lam * x)) (k * Real.exp (lam * x)) x := by
  have := (((hasDerivAt_id x).const_mul lam).exp).const_mul (k / lam)
  refine this.congr_deriv ?_
  simp only [id, mul_one]
  field_simp

/-! ## One orbit -/

section One

variable {ye : ℝ → Fin 6 → ℝ} {K κ : ℝ}

lemma re_Ib_bound (hc : Continuous ye) (hκ : 0 < κ) (hK : 0 ≤ K)
    (hnear : ∀ τ ≤ 0, ‖ye τ - Ep‖ ≤ K * Real.exp (κ * τ)) {τ : ℝ} (hτ : τ ≤ 0) :
    |(Ib ye τ).re - √6 * τ| ≤ K / κ := by
  have hfd : ∀ t, HasDerivAt (fun t => (Ib ye t).re - √6 * t)
      ((State.ofVec (ye t)).β₁.re - √6) t := by
    intro t
    have h1 : HasDerivAt (fun x => (Ib ye x).re) ((State.ofVec (ye t)).β₁.re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_Ib hc t)
    exact (h1.sub ((hasDerivAt_id t).const_mul √6)).congr_deriv (by ring)
  have key := CollinearScattering.norm_sub_le_of_norm_deriv_le
    (f := fun t => (Ib ye t).re - √6 * t)
    (f' := fun t => (State.ofVec (ye t)).β₁.re - √6)
    (B := fun x => K / κ * Real.exp (κ * x)) (B' := fun x => K * Real.exp (κ * x)) hτ
    (fun x _ => hfd x) (fun x _ => hasDerivAt_expB K κ x hκ)
    (fun x hx => by
      have e : (State.ofVec (ye x)).β₁.re - √6 = (ye x - Ep) 2 := by
        rw [Pi.sub_apply, Ep2]; rfl
      rw [e]
      exact (norm_le_pi_norm (ye x - Ep) 2).trans (hnear x hx.2))
  simp only [Ib_zero, Complex.zero_re, mul_zero, sub_zero, zero_sub, norm_neg,
    Real.norm_eq_abs, Real.exp_zero, mul_one] at key
  have h4 : 0 ≤ K / κ * Real.exp (κ * τ) := by positivity
  linarith

lemma norm_Z_eq (c : ℂ) (τ : ℝ) :
    ‖jacobiAlong ye 0 c τ‖ = ‖c‖ * Real.exp (Ib ye τ).re := by
  rw [jacobiAlong_eq, norm_mul, Complex.norm_exp]

lemma norm_Z_le (hc : Continuous ye) (hκ : 0 < κ) (hK : 0 ≤ K)
    (hnear : ∀ τ ≤ 0, ‖ye τ - Ep‖ ≤ K * Real.exp (κ * τ)) (c : ℂ) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖jacobiAlong ye 0 c τ‖ ≤ ‖c‖ * Real.exp (K / κ) * Real.exp (√6 * τ) := by
  rw [norm_Z_eq, mul_assoc, ← Real.exp_add]
  have := (abs_le.1 (re_Ib_bound hc hκ hK hnear hτ)).2
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _)

lemma norm_Z_ge (hc : Continuous ye) (hκ : 0 < κ) (hK : 0 ≤ K)
    (hnear : ∀ τ ≤ 0, ‖ye τ - Ep‖ ≤ K * Real.exp (κ * τ)) (c : ℂ) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖c‖ * Real.exp (-(K / κ)) * Real.exp (√6 * τ) ≤ ‖jacobiAlong ye 0 c τ‖ := by
  rw [norm_Z_eq, mul_assoc, ← Real.exp_add]
  have := (abs_le.1 (re_Ib_bound hc hκ hK hnear hτ)).1
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _)

lemma norm_ye_le (hnear : ∀ τ ≤ 0, ‖ye τ - Ep‖ ≤ K * Real.exp (κ * τ)) (hκ : 0 < κ)
    (hK : 0 ≤ K) {τ : ℝ} (hτ : τ ≤ 0) : ‖ye τ‖ ≤ ‖Ep‖ + K := by
  have h1 := hnear τ hτ
  have h2 : K * Real.exp (κ * τ) ≤ K :=
    mul_le_of_le_one_right hK (Real.exp_le_one_iff.2 (by nlinarith))
  have h3 : ‖ye τ‖ ≤ ‖Ep‖ + ‖ye τ - Ep‖ := by
    have := norm_add_le Ep (ye τ - Ep); rwa [add_sub_cancel] at this
  linarith

lemma norm_ζ_le (hnear : ∀ τ ≤ 0, ‖ye τ - Ep‖ ≤ K * Real.exp (κ * τ)) (hκ : 0 < κ)
    (hK : 0 ≤ K) {τ : ℝ} (hτ : τ ≤ 0) : ‖(State.ofVec (ye τ)).ζ‖ ≤ 2 * K + 1 := by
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

end One

/-! ## Two orbits -/

lemma norm_Ib_sub {ye ye' : ℝ → Fin 6 → ℝ} {d κ : ℝ} (hc : Continuous ye)
    (hc' : Continuous ye') (hκ : 0 < κ) (hd0 : 0 ≤ d)
    (hd : ∀ τ ≤ 0, ‖ye τ - ye' τ‖ ≤ d * Real.exp (κ * τ)) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖Ib ye τ - Ib ye' τ‖ ≤ 2 * d / κ := by
  have key := CollinearScattering.norm_sub_le_of_norm_deriv_le
    (f := fun t => Ib ye t - Ib ye' t)
    (f' := fun t => (State.ofVec (ye t)).β₁ - (State.ofVec (ye' t)).β₁)
    (B := fun x => (2 * d) / κ * Real.exp (κ * x)) (B' := fun x => (2 * d) * Real.exp (κ * x))
    hτ (fun x _ => (hasDerivAt_Ib hc x).sub (hasDerivAt_Ib hc' x))
    (fun x _ => hasDerivAt_expB (2 * d) κ x hκ)
    (fun x hx => by
      show ‖(⟨ye x 2, ye x 3⟩ : ℂ) - ⟨ye' x 2, ye' x 3⟩‖ ≤ _
      rw [mk_sub]
      have := hd x hx.2
      have h2 := norm_mk_le (ye x - ye' x) 2 3
      nlinarith)
  simp only [Ib_zero, sub_zero, zero_sub, norm_neg, mul_zero, Real.exp_zero, mul_one] at key
  have h4 : 0 ≤ 2 * d / κ * Real.exp (κ * τ) := by positivity
  linarith

/-- The first Jacobi vectors of two orbits with nearby angles. -/
lemma Z_sub {ye ye' : ℝ → Fin 6 → ℝ} {χ χ' : ℝ} {τ : ℝ}
    (hw : |χ - χ'| + ‖Ib ye τ - Ib ye' τ‖ ≤ 1) :
    ‖jacobiAlong ye 0 (Complex.exp (χ * Complex.I)) τ -
        jacobiAlong ye' 0 (Complex.exp (χ' * Complex.I)) τ‖
      ≤ 2 * ‖jacobiAlong ye' 0 (Complex.exp (χ' * Complex.I)) τ‖ *
        (|χ - χ'| + ‖Ib ye τ - Ib ye' τ‖) := by
  set w : ℂ := ((χ - χ' : ℝ) : ℂ) * Complex.I + (Ib ye τ - Ib ye' τ) with hwdef
  have hwn : ‖w‖ ≤ |χ - χ'| + ‖Ib ye τ - Ib ye' τ‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have e : jacobiAlong ye 0 (Complex.exp (χ * Complex.I)) τ
      = jacobiAlong ye' 0 (Complex.exp (χ' * Complex.I)) τ * Complex.exp w := by
    rw [jacobiAlong_eq, jacobiAlong_eq, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    rw [hwdef]
    push_cast
    ring
  rw [e, ← mul_sub_one, norm_mul]
  have := Complex.norm_exp_sub_one_le (hwn.trans hw)
  have h0 := norm_nonneg (jacobiAlong ye' 0 (Complex.exp (χ' * Complex.I)) τ)
  calc _ ≤ ‖jacobiAlong ye' 0 (Complex.exp (χ' * Complex.I)) τ‖ * (2 * ‖w‖) :=
        mul_le_mul_of_nonneg_left this h0
    _ ≤ _ := by nlinarith

/-! ## Sizes -/

lemma sqrt_exp (x : ℝ) : √(Real.exp x) = Real.exp (x / 2) := by
  have : Real.exp x = Real.exp (x / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  rw [this, Real.sqrt_sq (Real.exp_pos _).le]

lemma norm_le_size (z₁ z₂ : ℂ) : ‖z₁‖ ≤ size z₁ z₂ := by
  unfold size inertia
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  calc ‖z₁‖ = √(‖z₁‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖z₂‖])

lemma size_nonneg (z₁ z₂ : ℂ) : 0 ≤ size z₁ z₂ := Real.sqrt_nonneg _

lemma size_sq (z₁ z₂ : ℂ) : size z₁ z₂ ^ 2 = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 := by
  unfold size inertia
  rw [Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)),
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]

lemma size_add_le (a b c d : ℂ) : size (a + b) (c + d) ≤ size a c + size b d := by
  have h1 := size_nonneg a c
  have h2 := size_nonneg b d
  have hs1 := size_sq a c
  have hs2 := size_sq b d
  have hab := norm_add_le a b
  have hcd := norm_add_le c d
  have hcs : ‖a‖ * ‖b‖ + ‖c‖ * ‖d‖ ≤ size a c * size b d := by
    have h3 : (‖a‖ * ‖b‖ + ‖c‖ * ‖d‖) ^ 2 ≤ (size a c * size b d) ^ 2 := by
      rw [mul_pow, hs1, hs2]
      nlinarith [sq_nonneg (‖a‖ * ‖d‖ - ‖c‖ * ‖b‖)]
    exact le_of_sq_le_sq h3 (mul_nonneg h1 h2)
  have h4 : size (a + b) (c + d) ^ 2 ≤ (size a c + size b d) ^ 2 := by
    rw [size_sq]
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c, norm_nonneg d,
      norm_nonneg (a + b), norm_nonneg (c + d)]
  exact le_of_sq_le_sq h4 (add_nonneg h1 h2)

lemma size_sub_le (a b c d : ℂ) : |size a c - size b d| ≤ ‖a - b‖ + ‖c - d‖ := by
  have h1 : size a c ≤ size b d + (‖a - b‖ + ‖c - d‖) := by
    have := size_add_le b (a - b) d (c - d)
    rw [add_sub_cancel, add_sub_cancel] at this
    linarith [CollisionMember.size_le (a - b) (c - d)]
  have h2 : size b d ≤ size a c + (‖a - b‖ + ‖c - d‖) := by
    have := size_add_le a (b - a) c (d - c)
    rw [add_sub_cancel, add_sub_cancel] at this
    have h3 := CollisionMember.size_le (b - a) (d - c)
    rw [norm_sub_rev b a, norm_sub_rev d c] at h3
    linarith
  rw [abs_le]
  constructor <;> linarith

lemma xsqrt_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x * √x - y * √y| ≤ |x - y| * (√x + √y) := by
  have ha := Real.sqrt_nonneg x
  have hb := Real.sqrt_nonneg y
  have e1 : x * √x - y * √y = (√x - √y) * (√x ^ 2 + √x * √y + √y ^ 2) := by
    have h1 : x * √x = √x ^ 3 := by rw [pow_succ, Real.sq_sqrt hx]
    have h2 : y * √y = √y ^ 3 := by rw [pow_succ, Real.sq_sqrt hy]
    rw [h1, h2]; ring
  have e2 : x - y = (√x - √y) * (√x + √y) := by
    have : (√x - √y) * (√x + √y) = √x ^ 2 - √y ^ 2 := by ring
    rw [this, Real.sq_sqrt hx, Real.sq_sqrt hy]
  rw [e1, e2, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √x ^ 2 + √x * √y + √y ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ √x + √y)]
  have h3 : √x ^ 2 + √x * √y + √y ^ 2 ≤ (√x + √y) * (√x + √y) := by nlinarith
  calc |√x - √y| * (√x ^ 2 + √x * √y + √y ^ 2) ≤ |√x - √y| * ((√x + √y) * (√x + √y)) :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ = _ := by ring

lemma bigR_sub_le (a b c d : ℂ) :
    |bigR a c - bigR b d| ≤ (‖a - b‖ + ‖c - d‖) * (√(size a c) + √(size b d)) := by
  unfold bigR
  refine (xsqrt_sub (size_nonneg a c) (size_nonneg b d)).trans ?_
  exact mul_le_mul_of_nonneg_right (size_sub_le a b c d) (by positivity)

/-! ## The physical time -/

section Time

variable {lam : ℝ}

lemma tt_upper {tt f : ℝ → ℝ} {k : ℝ} (hlam : 0 < lam)
    (hd : ∀ τ ≤ 0, HasDerivAt tt (f τ) τ) (hf : ∀ τ ≤ 0, |f τ| ≤ k * Real.exp (lam * τ))
    (hlim : Tendsto tt atBot (𝓝 0)) {τ : ℝ} (hτ : τ ≤ 0) :
    |tt τ| ≤ k / lam * Real.exp (lam * τ) := by
  have hk : 0 ≤ k := by
    have := (abs_nonneg _).trans (hf 0 le_rfl)
    rw [mul_zero, Real.exp_zero, mul_one] at this
    exact this
  have hb : ∀ σ ≤ τ, |tt τ - tt σ| ≤ k / lam * Real.exp (lam * τ) := by
    intro σ hσ
    have key := CollinearScattering.norm_sub_le_of_norm_deriv_le (f := tt) (f' := f)
      (B := fun x => k / lam * Real.exp (lam * x)) (B' := fun x => k * Real.exp (lam * x)) hσ
      (fun x hx => hd x (hx.2.trans hτ)) (fun x _ => hasDerivAt_expB k lam x hlam)
      (fun x hx => by rw [Real.norm_eq_abs]; exact hf x (hx.2.trans hτ))
    rw [Real.norm_eq_abs] at key
    have : 0 ≤ k / lam * Real.exp (lam * σ) := by positivity
    linarith
  have h1 : Tendsto (fun σ => |tt τ - tt σ|) atBot (𝓝 |tt τ - 0|) :=
    (tendsto_const_nhds.sub hlim).abs
  rw [sub_zero] at h1
  exact le_of_tendsto h1 (eventually_atBot.2 ⟨τ, hb⟩)

lemma tt_lower {tt f : ℝ → ℝ} {k : ℝ} (hlam : 0 < lam)
    (hd : ∀ τ ≤ 0, HasDerivAt tt (f τ) τ) (hf : ∀ τ ≤ 0, k * Real.exp (lam * τ) ≤ f τ)
    (hlim : Tendsto tt atBot (𝓝 0)) {τ : ℝ} (hτ : τ ≤ 0) :
    k / lam * Real.exp (lam * τ) ≤ tt τ := by
  set g : ℝ → ℝ := fun x => tt x - k / lam * Real.exp (lam * x) with hg
  have hgd : ∀ x ≤ 0, HasDerivAt g (f x - k * Real.exp (lam * x)) x := fun x hx =>
    (hd x hx).sub (hasDerivAt_expB k lam x hlam)
  have hmono : MonotoneOn g (Iic 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0) (fun x hx =>
      (hgd x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Iic] at hx
      exact (hgd x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Iic] at hx
      rw [(hgd x (le_of_lt hx)).deriv]
      linarith [hf x (le_of_lt hx)]
  have hglim : Tendsto g atBot (𝓝 0) := by
    have h1 : Tendsto (fun x => k / lam * Real.exp (lam * x)) atBot (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hlam)).const_mul
        (k / lam)
      rw [mul_zero] at this
      exact this
    have := hlim.sub h1
    rwa [sub_zero] at this
  have : 0 ≤ g τ := le_of_tendsto hglim (eventually_atBot.2 ⟨τ, fun σ hσ =>
    hmono (show σ ≤ 0 by linarith) hτ hσ⟩)
  simp only [hg] at this
  linarith

lemma tt_sub {tt tt' f f' : ℝ → ℝ} {k : ℝ} (hlam : 0 < lam)
    (hd : ∀ τ ≤ 0, HasDerivAt tt (f τ) τ) (hd' : ∀ τ ≤ 0, HasDerivAt tt' (f' τ) τ)
    (hf : ∀ τ ≤ 0, |f τ - f' τ| ≤ k * Real.exp (lam * τ))
    (hlim : Tendsto tt atBot (𝓝 0)) (hlim' : Tendsto tt' atBot (𝓝 0)) {τ : ℝ} (hτ : τ ≤ 0) :
    |tt τ - tt' τ| ≤ k / lam * Real.exp (lam * τ) := by
  have := tt_upper (tt := fun x => tt x - tt' x) (f := fun x => f x - f' x) hlam
    (fun x hx => (hd x hx).sub (hd' x hx)) hf (by simpa using hlim.sub hlim') hτ
  exact this

end Time

end

end CollinearScattering.CollisionEstimates
