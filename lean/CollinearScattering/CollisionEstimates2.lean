/-
Estimates near the collision for motions given by the reconstruction (`Rep`), uniform in the
data.

* `Rep ye χ tt q p K κ`: for `τ ≤ 0` the motion `(q, p)` at the time `tt τ` is the
  reconstruction from `ye τ` and `Z = exp (i χ) exp (∫₀^τ β₁)`, `tt' = bigR`, `tt → 0` at `-∞`,
  and `ye` approaches `Ep` like `K exp (κ τ)`.
* `tt_le`, `tt_ge`: `tt τ ≍ exp (λ τ)`, `λ = 3√6/2`.
* `vel_cube`: `‖p ξ i‖³ ξ` is bounded for `ξ ∈ (0, tt 0]`.
* `pos_sub_matched`, `tt_sub_rep`: two such motions with data `h`-close differ by
  `O(h exp (√6 τ))` in position at matched `τ`, and their times by `O(h exp (λ τ))`.
* `pos_sub_time`: at equal physical time `t`, `‖q t i - q' t i‖ ≤ C h t^(2/3)`.
-/
import CollinearScattering.CollisionEstimates

open Filter Topology Set Metric

namespace CollinearScattering.CollisionEstimates

open Reduced GlobalGluing LagrangeEjection EjectionFamily FullImage CollisionOrbit
  CollisionMember CollisionFamily

noncomputable section

/-- The first Jacobi vector along `ye` with `exp (i χ)` at `τ = 0`. -/
def Zc (ye : ℝ → Fin 6 → ℝ) (χ : ℝ) : ℝ → ℂ := jacobiAlong ye 0 (Complex.exp (χ * Complex.I))

structure Rep (ye : ℝ → Fin 6 → ℝ) (χ : ℝ) (tt : ℝ → ℝ) (q p : ℝ → Fin 3 → Pt) (K κ : ℝ) :
    Prop where
  cont : Continuous ye
  near : ∀ τ ≤ 0, ‖ye τ - Ep‖ ≤ K * Real.exp (κ * τ)
  mono : StrictMonoOn tt (Iic 0)
  lim : Tendsto tt atBot (𝓝 0)
  pos : ∀ τ ≤ 0, 0 < tt τ
  deriv : ∀ τ ≤ 0, HasDerivAt tt (bigR (Zc ye χ τ) ((State.ofVec (ye τ)).ζ * Zc ye χ τ)) τ
  q_eq : ∀ τ ≤ 0, q (tt τ) = reconQ (ye τ) (Zc ye χ τ)
  p_eq : ∀ τ ≤ 0, p (tt τ) = reconP (ye τ) (Zc ye χ τ)
  newton : NewtonOn 1 (fun _ => 1) q p (Ioi 0)

/-- `λ = 3√6/2`. -/
def lamC : ℝ := 3 * √6 / 2

lemma lamC_pos : 0 < lamC := by unfold lamC; positivity

def cA (K κ : ℝ) : ℝ := Real.exp (K / κ)
def cA' (K κ : ℝ) : ℝ := Real.exp (-(K / κ))
def cS0 (K κ : ℝ) : ℝ := (1 + (2 * K + 1)) * cA K κ

/-- The coefficients of the bodies. -/
def kmax : ℝ := ∑ i : Fin 3, (‖bodyCoef₁ i‖ + ‖bodyCoef₂ i‖)
def Kb : ℝ := ‖ofCL‖ * kmax

lemma kmax_nonneg : 0 ≤ kmax := Finset.sum_nonneg fun i _ => by positivity

lemma Kb_nonneg : 0 ≤ Kb := mul_nonneg (norm_nonneg _) kmax_nonneg

lemma coef_le (i : Fin 3) : ‖bodyCoef₁ i‖ + ‖bodyCoef₂ i‖ ≤ kmax :=
  Finset.single_le_sum (f := fun i => ‖bodyCoef₁ i‖ + ‖bodyCoef₂ i‖)
    (fun j _ => by positivity) (Finset.mem_univ i)

lemma norm_bodies_le (u v : ℂ) (i : Fin 3) : ‖bodies u v i‖ ≤ Kb * (‖u‖ + ‖v‖) := by
  unfold bodies
  refine (ofCL.le_opNorm _).trans ?_
  unfold Kb
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 := coef_le i
  calc ‖bodyCoef₁ i * u + bodyCoef₂ i * v‖ ≤ ‖bodyCoef₁ i‖ * ‖u‖ + ‖bodyCoef₂ i‖ * ‖v‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ kmax * ‖u‖ + kmax * ‖v‖ := by
        gcongr
        · linarith [norm_nonneg (bodyCoef₂ i)]
        · linarith [norm_nonneg (bodyCoef₁ i)]
    _ = _ := by ring

lemma bodies_sub (u v u' v' : ℂ) (i : Fin 3) :
    bodies u v i - bodies u' v' i = bodies (u - u') (v - v') i := by
  unfold bodies
  rw [← map_sub]
  congr 1
  ring

lemma norm_cexp_I (χ : ℝ) : ‖Complex.exp (χ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I χ

lemma sqrt_mul_exp {S : ℝ} (hS : 0 ≤ S) (τ : ℝ) :
    √(S * Real.exp (√6 * τ)) = √S * Real.exp (√6 / 2 * τ) := by
  rw [Real.sqrt_mul hS, sqrt_exp]
  congr 2
  ring

lemma exp_lam (τ : ℝ) : Real.exp (√6 * τ) * Real.exp (√6 / 2 * τ) = Real.exp (lamC * τ) := by
  rw [← Real.exp_add]
  congr 1
  unfold lamC
  ring

section One

variable {ye : ℝ → Fin 6 → ℝ} {χ : ℝ} {tt : ℝ → ℝ} {q p : ℝ → Fin 3 → Pt} {K κ : ℝ}

lemma Rep.Z_le (h : Rep ye χ tt q p K κ) (hκ : 0 < κ) (hK : 0 ≤ K) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖Zc ye χ τ‖ ≤ cA K κ * Real.exp (√6 * τ) := by
  have := norm_Z_le h.cont hκ hK h.near (Complex.exp (χ * Complex.I)) hτ
  rwa [norm_cexp_I, one_mul] at this

lemma Rep.Z_ge (h : Rep ye χ tt q p K κ) (hκ : 0 < κ) (hK : 0 ≤ K) {τ : ℝ} (hτ : τ ≤ 0) :
    cA' K κ * Real.exp (√6 * τ) ≤ ‖Zc ye χ τ‖ := by
  have := norm_Z_ge h.cont hκ hK h.near (Complex.exp (χ * Complex.I)) hτ
  rwa [norm_cexp_I, one_mul] at this

lemma Rep.size_le (h : Rep ye χ tt q p K κ) (hκ : 0 < κ) (hK : 0 ≤ K) {τ : ℝ} (hτ : τ ≤ 0) :
    size (Zc ye χ τ) ((State.ofVec (ye τ)).ζ * Zc ye χ τ) ≤ cS0 K κ * Real.exp (√6 * τ) := by
  refine (CollisionMember.size_le _ _).trans ?_
  rw [norm_mul]
  have h1 := h.Z_le hκ hK hτ
  have h2 := norm_ζ_le h.near hκ hK hτ
  have h3 : ‖(State.ofVec (ye τ)).ζ‖ * ‖Zc ye χ τ‖ ≤ (2 * K + 1) * ‖Zc ye χ τ‖ :=
    mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have h4 : (1 + (2 * K + 1)) * ‖Zc ye χ τ‖ ≤ (1 + (2 * K + 1)) * (cA K κ * Real.exp (√6 * τ)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  unfold cS0
  nlinarith

lemma cS0_nonneg (hK : 0 ≤ K) : 0 ≤ cS0 K κ := by unfold cS0 cA; positivity

lemma Rep.bigR_le (h : Rep ye χ tt q p K κ) (hκ : 0 < κ) (hK : 0 ≤ K) {τ : ℝ} (hτ : τ ≤ 0) :
    bigR (Zc ye χ τ) ((State.ofVec (ye τ)).ζ * Zc ye χ τ)
      ≤ cS0 K κ * √(cS0 K κ) * Real.exp (lamC * τ) := by
  refine (bigR_le_of (h.size_le hκ hK hτ)).trans (le_of_eq ?_)
  rw [sqrt_mul_exp (cS0_nonneg hK), ← exp_lam]
  ring

lemma Rep.bigR_ge (h : Rep ye χ tt q p K κ) (hκ : 0 < κ) (hK : 0 ≤ K) {τ : ℝ} (hτ : τ ≤ 0) :
    cA' K κ * √(cA' K κ) * Real.exp (lamC * τ)
      ≤ bigR (Zc ye χ τ) ((State.ofVec (ye τ)).ζ * Zc ye χ τ) := by
  have h1 := h.Z_ge hκ hK hτ
  have h2 := norm_le_size (Zc ye χ τ) ((State.ofVec (ye τ)).ζ * Zc ye χ τ)
  have hA : 0 ≤ cA' K κ := by unfold cA'; positivity
  have e : cA' K κ * √(cA' K κ) * Real.exp (lamC * τ)
      = (cA' K κ * Real.exp (√6 * τ)) * √(cA' K κ * Real.exp (√6 * τ)) := by
    rw [sqrt_mul_exp hA, ← exp_lam]; ring
  rw [e]
  unfold bigR
  exact mul_le_mul (h1.trans h2) (Real.sqrt_le_sqrt (h1.trans h2)) (Real.sqrt_nonneg _)
    (size_nonneg _ _)

lemma bigR_nonneg' (a b : ℂ) : 0 ≤ bigR a b := by
  unfold bigR; exact mul_nonneg (size_nonneg a b) (Real.sqrt_nonneg _)

lemma Rep.tt_le (h : Rep ye χ tt q p K κ) (hκ : 0 < κ) (hK : 0 ≤ K) {τ : ℝ} (hτ : τ ≤ 0) :
    tt τ ≤ cS0 K κ * √(cS0 K κ) / lamC * Real.exp (lamC * τ) := by
  have := tt_upper (tt := tt) lamC_pos h.deriv (fun x hx => by
    rw [abs_of_nonneg (bigR_nonneg' _ _)]; exact h.bigR_le hκ hK hx) h.lim hτ
  exact (le_abs_self _).trans this

lemma Rep.tt_ge (h : Rep ye χ tt q p K κ) (hκ : 0 < κ) (hK : 0 ≤ K) {τ : ℝ} (hτ : τ ≤ 0) :
    cA' K κ * √(cA' K κ) / lamC * Real.exp (lamC * τ) ≤ tt τ :=
  tt_lower lamC_pos h.deriv (fun x hx => h.bigR_ge hκ hK hx) h.lim hτ

/-- Every time in `(0, tt 0]` is `tt τ` for some `τ ≤ 0`. -/
lemma Rep.exists_tau (h : Rep ye χ tt q p K κ) {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ tt 0) :
    ∃ τ ≤ 0, tt τ = ξ := by
  obtain ⟨σ, hσξ, hσ0⟩ :=
    ((h.lim.eventually (gt_mem_nhds hξ)).and (eventually_le_atBot 0)).exists
  have hc : ContinuousOn tt (Icc σ 0) := fun x hx =>
    (h.deriv x hx.2).continuousAt.continuousWithinAt
  obtain ⟨τ, hτ, hτξ⟩ := intermediate_value_Icc hσ0 hc ⟨hσξ.le, hξ1⟩
  exact ⟨τ, hτ.2, hτξ⟩

/-- The constant of the velocity bound. -/
def cP (K κ : ℝ) : ℝ := Kb * (2 * (2 * (‖Ep‖ + K))) / √(cA' K κ)

lemma Rep.vel_le (h : Rep ye χ tt q p K κ) (hκ : 0 < κ) (hK : 0 ≤ K) {τ : ℝ} (hτ : τ ≤ 0)
    (i : Fin 3) : ‖p (tt τ) i‖ ≤ cP K κ * Real.exp (-(√6 / 2 * τ)) := by
  rw [h.p_eq τ hτ]
  set Z := Zc ye χ τ
  set R := bigR Z ((State.ofVec (ye τ)).ζ * Z)
  have hZ1 := h.Z_ge hκ hK hτ
  have hA : 0 < cA' K κ := by unfold cA'; positivity
  have hZpos : 0 < ‖Z‖ := lt_of_lt_of_le (by positivity) hZ1
  have hR : ‖Z‖ * √‖Z‖ ≤ R := by
    have h2 := norm_le_size Z ((State.ofVec (ye τ)).ζ * Z)
    unfold R bigR
    exact mul_le_mul h2 (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (size_nonneg _ _)
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hq : ‖Z‖ / R ≤ Real.exp (-(√6 / 2 * τ)) / √(cA' K κ) := by
    rw [div_le_div_iff₀ hRpos (Real.sqrt_pos.2 hA)]
    have h3 : √(cA' K κ * Real.exp (√6 * τ)) ≤ √‖Z‖ := Real.sqrt_le_sqrt hZ1
    rw [sqrt_mul_exp hA.le] at h3
    have h4 : Real.exp (-(√6 / 2 * τ)) * Real.exp (√6 / 2 * τ) = 1 := by
      rw [← Real.exp_add]; simp
    have h5 : ‖Z‖ * √(cA' K κ) ≤ ‖Z‖ * (√‖Z‖ * Real.exp (-(√6 / 2 * τ))) := by
      have : √(cA' K κ) = √(cA' K κ) * Real.exp (√6 / 2 * τ) * Real.exp (-(√6 / 2 * τ)) := by
        rw [mul_assoc, mul_comm (Real.exp _), h4, mul_one]
      rw [this]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    have h6 : ‖Z‖ * (√‖Z‖ * Real.exp (-(√6 / 2 * τ))) ≤ Real.exp (-(√6 / 2 * τ)) * R := by
      have := mul_le_mul_of_nonneg_right hR (Real.exp_pos (-(√6 / 2 * τ))).le
      linarith
    linarith
  have hβ : ∀ w : Fin 6 → ℝ, ‖w‖ ≤ ‖Ep‖ + K → ‖(State.ofVec w).β₁‖ ≤ 2 * (‖Ep‖ + K) ∧
      ‖(State.ofVec w).β₂‖ ≤ 2 * (‖Ep‖ + K) := fun w hw =>
    ⟨(norm_mk_le w 2 3).trans (by linarith), (norm_mk_le w 4 5).trans (by linarith)⟩
  obtain ⟨hb1, hb2⟩ := hβ (ye τ) (norm_ye_le h.near hκ hK hτ)
  refine (norm_bodies_le _ _ i).trans ?_
  rw [norm_div, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hRpos]
  have hE : 0 ≤ ‖Ep‖ + K := by positivity
  have e1 : ‖(State.ofVec (ye τ)).β₁‖ * ‖Z‖ / R = ‖(State.ofVec (ye τ)).β₁‖ * (‖Z‖ / R) := by
    ring
  have e2 : ‖(State.ofVec (ye τ)).β₂‖ * ‖Z‖ / R = ‖(State.ofVec (ye τ)).β₂‖ * (‖Z‖ / R) := by
    ring
  rw [e1, e2]
  have hq0 : 0 ≤ ‖Z‖ / R := by positivity
  have h7 : ‖(State.ofVec (ye τ)).β₁‖ * (‖Z‖ / R) + ‖(State.ofVec (ye τ)).β₂‖ * (‖Z‖ / R)
      ≤ 2 * (2 * (‖Ep‖ + K)) * (Real.exp (-(√6 / 2 * τ)) / √(cA' K κ)) := by
    have := mul_le_mul hb1 hq (by positivity) (by positivity)
    have := mul_le_mul hb2 hq (by positivity) (by positivity)
    linarith
  calc Kb * (‖(State.ofVec (ye τ)).β₁‖ * (‖Z‖ / R) + ‖(State.ofVec (ye τ)).β₂‖ * (‖Z‖ / R))
      ≤ Kb * (2 * (2 * (‖Ep‖ + K)) * (Real.exp (-(√6 / 2 * τ)) / √(cA' K κ))) :=
        mul_le_mul_of_nonneg_left h7 Kb_nonneg
    _ = _ := by unfold cP; ring

/-- The cube of the speed times the time is bounded before the entrance. -/
lemma Rep.vel_cube (h : Rep ye χ tt q p K κ) (hκ : 0 < κ) (hK : 0 ≤ K) {ξ : ℝ} (hξ : 0 < ξ)
    (hξ1 : ξ ≤ tt 0) (i : Fin 3) :
    ‖p ξ i‖ ^ 3 * ξ ≤ cP K κ ^ 3 * (cS0 K κ * √(cS0 K κ) / lamC) := by
  obtain ⟨τ, hτ, rfl⟩ := h.exists_tau hξ hξ1
  have h1 := h.vel_le hκ hK hτ i
  have h2 := h.tt_le hκ hK hτ
  have hP : 0 ≤ cP K κ * Real.exp (-(√6 / 2 * τ)) := (norm_nonneg _).trans h1
  have h3 : ‖p (tt τ) i‖ ^ 3 ≤ (cP K κ * Real.exp (-(√6 / 2 * τ))) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 3
  have e : (cP K κ * Real.exp (-(√6 / 2 * τ))) ^ 3 * Real.exp (lamC * τ) = cP K κ ^ 3 := by
    rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    have : (↑(3 : ℕ) : ℝ) * -(√6 / 2 * τ) + lamC * τ = 0 := by unfold lamC; push_cast; ring
    rw [this, Real.exp_zero, mul_one]
  have hc : 0 ≤ cS0 K κ * √(cS0 K κ) / lamC := by
    have := cS0_nonneg (κ := κ) hK; have := lamC_pos; positivity
  calc ‖p (tt τ) i‖ ^ 3 * tt τ
      ≤ (cP K κ * Real.exp (-(√6 / 2 * τ))) ^ 3 *
        (cS0 K κ * √(cS0 K κ) / lamC * Real.exp (lamC * τ)) :=
        mul_le_mul h3 h2 (h.pos τ hτ).le (by positivity)
    _ = cP K κ ^ 3 * (cS0 K κ * √(cS0 K κ) / lamC) := by
        rw [← e]; ring

end One

lemma cube_exp (τ : ℝ) : Real.exp (-(√6 / 2 * τ)) ^ 3 * Real.exp (lamC * τ) = 1 := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  have : (↑(3 : ℕ) : ℝ) * -(√6 / 2 * τ) + lamC * τ = 0 := by unfold lamC; push_cast; ring
  rw [this, Real.exp_zero]

lemma exp_half_lam (τ : ℝ) :
    Real.exp (-(√6 / 2 * τ)) * Real.exp (lamC * τ) = Real.exp (√6 * τ) := by
  rw [← Real.exp_add]; congr 1; unfold lamC; ring

/-- Mean value bound on the segment between two times. -/
lemma mvt_uIcc {f f' : ℝ → Pt} {a b C : ℝ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) (hb : ∀ x ∈ uIcc a b, ‖f' x‖ ≤ C) :
    ‖f a - f b‖ ≤ C * |a - b| := by
  have key : ∀ u v : ℝ, u ≤ v → (∀ x ∈ Icc u v, HasDerivAt f (f' x) x) →
      (∀ x ∈ Icc u v, ‖f' x‖ ≤ C) → ‖f v - f u‖ ≤ C * (v - u) := fun u v huv hf hb =>
    norm_image_sub_le_of_norm_deriv_le_segment' (fun x hx => (hf x hx).hasDerivWithinAt)
      (fun x hx => hb x (Ico_subset_Icc_self hx)) v ⟨huv, le_rfl⟩
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at hf hb
    rw [norm_sub_rev, abs_of_nonpos (by linarith), neg_sub]
    exact key a b hab hf hb
  · rw [uIcc_of_ge hab] at hf hb
    rw [abs_of_nonneg (by linarith)]
    exact key b a hab hf hb

/-! ## Two motions -/

section Two

variable {ye ye' : ℝ → Fin 6 → ℝ} {χ χ' : ℝ} {tt tt' : ℝ → ℝ} {q p q' p' : ℝ → Fin 3 → Pt}
  {K κ d : ℝ}

def cD (K κ : ℝ) : ℝ := (2 + 2 * (2 * K + 1) + κ) * cA K κ

lemma cA_pos : 0 < cA K κ := Real.exp_pos _

lemma cA'_pos : 0 < cA' K κ := Real.exp_pos _

lemma cD_nonneg (hK : 0 ≤ K) (hκ : 0 < κ) : 0 ≤ cD K κ := by
  unfold cD; have := cA_pos (K := K) (κ := κ); positivity

lemma ζ_sub_le (w w' : Fin 6 → ℝ) :
    ‖(State.ofVec w).ζ - (State.ofVec w').ζ‖ ≤ 2 * ‖w - w'‖ := by
  have : (State.ofVec w).ζ - (State.ofVec w').ζ = ⟨(w - w') 0, (w - w') 1⟩ := mk_sub w w' 0 1
  rw [this]
  exact norm_mk_le _ 0 1

/-- The data of the reduced orbits at matched `τ`. -/
lemma Rep.data_sub (h : Rep ye χ tt q p K κ) (h' : Rep ye' χ' tt' q' p' K κ) (hκ : 0 < κ)
    (hK : 0 ≤ K) (hd0 : 0 ≤ d) (hd : ∀ τ ≤ 0, ‖ye τ - ye' τ‖ ≤ d * Real.exp (κ * τ))
    (hH : |χ - χ'| + 2 * d / κ ≤ 1) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖Zc ye χ τ - Zc ye' χ' τ‖ +
        ‖(State.ofVec (ye τ)).ζ * Zc ye χ τ - (State.ofVec (ye' τ)).ζ * Zc ye' χ' τ‖
      ≤ cD K κ * (|χ - χ'| + 2 * d / κ) * Real.exp (√6 * τ) := by
  set H := |χ - χ'| + 2 * d / κ
  set E := Real.exp (√6 * τ)
  have hE : 0 < E := Real.exp_pos _
  have hIb := norm_Ib_sub h.cont h'.cont hκ hd0 hd hτ
  have hH0 : |χ - χ'| + ‖Ib ye τ - Ib ye' τ‖ ≤ H := by unfold H; linarith
  have hZ' := h'.Z_le hκ hK hτ
  have hdZ : ‖Zc ye χ τ - Zc ye' χ' τ‖ ≤ 2 * (cA K κ * E) * H := by
    have := Z_sub (ye := ye) (ye' := ye') (χ := χ) (χ' := χ') (τ := τ) (hH0.trans hH)
    refine this.trans ?_
    have h0 : 0 ≤ |χ - χ'| + ‖Ib ye τ - Ib ye' τ‖ := by positivity
    have hA0 := cA_pos (K := K) (κ := κ)
    exact mul_le_mul (by unfold Zc at hZ'; linarith) hH0 h0 (by positivity)
  have hζ := norm_ζ_le h.near hκ hK hτ
  have hdζ : ‖(State.ofVec (ye τ)).ζ - (State.ofVec (ye' τ)).ζ‖ ≤ κ * H := by
    refine (ζ_sub_le _ _).trans ?_
    have h1 := hd τ hτ
    have h2 : d * Real.exp (κ * τ) ≤ d :=
      mul_le_of_le_one_right hd0 (Real.exp_le_one_iff.2 (by nlinarith))
    have h3 : κ * H = κ * |χ - χ'| + 2 * d := by unfold H; field_simp
    have h4 : 0 ≤ κ * |χ - χ'| := by positivity
    linarith
  have e : (State.ofVec (ye τ)).ζ * Zc ye χ τ - (State.ofVec (ye' τ)).ζ * Zc ye' χ' τ
      = (State.ofVec (ye τ)).ζ * (Zc ye χ τ - Zc ye' χ' τ)
        + ((State.ofVec (ye τ)).ζ - (State.ofVec (ye' τ)).ζ) * Zc ye' χ' τ := by ring
  have hH1 : 0 ≤ H := by unfold H; positivity
  have h5 : ‖(State.ofVec (ye τ)).ζ * Zc ye χ τ - (State.ofVec (ye' τ)).ζ * Zc ye' χ' τ‖
      ≤ (2 * K + 1) * (2 * (cA K κ * E) * H) + κ * H * (cA K κ * E) := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul hζ hdZ (norm_nonneg _) (by positivity))
      (mul_le_mul hdζ hZ' (norm_nonneg _) (by positivity))
  have : cD K κ * H * E = 2 * (cA K κ * E) * H +
      ((2 * K + 1) * (2 * (cA K κ * E) * H) + κ * H * (cA K κ * E)) := by unfold cD; ring
  rw [this]
  exact add_le_add hdZ h5

/-- Positions at matched `τ`. -/
lemma Rep.pos_sub_matched (h : Rep ye χ tt q p K κ) (h' : Rep ye' χ' tt' q' p' K κ)
    (hκ : 0 < κ) (hK : 0 ≤ K) (hd0 : 0 ≤ d)
    (hd : ∀ τ ≤ 0, ‖ye τ - ye' τ‖ ≤ d * Real.exp (κ * τ)) (hH : |χ - χ'| + 2 * d / κ ≤ 1)
    {τ : ℝ} (hτ : τ ≤ 0) (i : Fin 3) :
    ‖q (tt τ) i - q' (tt' τ) i‖
      ≤ Kb * cD K κ * (|χ - χ'| + 2 * d / κ) * Real.exp (√6 * τ) := by
  rw [h.q_eq τ hτ, h'.q_eq τ hτ]
  unfold reconQ
  rw [bodies_sub]
  refine (norm_bodies_le _ _ i).trans ?_
  have := mul_le_mul_of_nonneg_left (h.data_sub h' hκ hK hd0 hd hH hτ) Kb_nonneg
  refine this.trans (le_of_eq ?_)
  ring

def cT (K κ : ℝ) : ℝ := 2 * cD K κ * √(cS0 K κ) / lamC

/-- The physical times at matched `τ`. -/
lemma Rep.tt_sub_rep (h : Rep ye χ tt q p K κ) (h' : Rep ye' χ' tt' q' p' K κ)
    (hκ : 0 < κ) (hK : 0 ≤ K) (hd0 : 0 ≤ d)
    (hd : ∀ τ ≤ 0, ‖ye τ - ye' τ‖ ≤ d * Real.exp (κ * τ)) (hH : |χ - χ'| + 2 * d / κ ≤ 1)
    {τ : ℝ} (hτ : τ ≤ 0) :
    |tt τ - tt' τ| ≤ cT K κ * (|χ - χ'| + 2 * d / κ) * Real.exp (lamC * τ) := by
  set H := |χ - χ'| + 2 * d / κ
  have hf : ∀ x ≤ 0, |bigR (Zc ye χ x) ((State.ofVec (ye x)).ζ * Zc ye χ x)
      - bigR (Zc ye' χ' x) ((State.ofVec (ye' x)).ζ * Zc ye' χ' x)|
      ≤ (2 * cD K κ * √(cS0 K κ) * H) * Real.exp (lamC * x) := by
    intro x hx
    refine (bigR_sub_le _ _ _ _).trans ?_
    have h1 := h.data_sub h' hκ hK hd0 hd hH hx
    have hs : ∀ (w : ℝ → Fin 6 → ℝ) (c : ℝ) (t : ℝ → ℝ) (Q P : ℝ → Fin 3 → Pt),
        Rep w c t Q P K κ → √(size (Zc w c x) ((State.ofVec (w x)).ζ * Zc w c x))
          ≤ √(cS0 K κ) * Real.exp (√6 / 2 * x) := by
      intro w c t Q P hr
      rw [← sqrt_mul_exp (cS0_nonneg hK)]
      exact Real.sqrt_le_sqrt (hr.size_le hκ hK hx)
    have h2 := hs ye χ tt q p h
    have h3 := hs ye' χ' tt' q' p' h'
    have hH0 : 0 ≤ H := by unfold H; positivity
    have := mul_le_mul h1 (add_le_add h2 h3) (by positivity)
      (by have := cD_nonneg hK hκ; positivity)
    refine this.trans (le_of_eq ?_)
    rw [← exp_lam]; ring
  have := tt_sub lamC_pos h.deriv h'.deriv hf h.lim h'.lim hτ
  refine this.trans (le_of_eq ?_)
  unfold cT; ring

/-- The entrance time `tt 0` is Lipschitz in the data. -/
lemma Rep.tt0_sub (h : Rep ye χ tt q p K κ) (h' : Rep ye' χ' tt' q' p' K κ)
    (hκ : 0 < κ) (hK : 0 ≤ K) (hd0 : 0 ≤ d)
    (hd : ∀ τ ≤ 0, ‖ye τ - ye' τ‖ ≤ d * Real.exp (κ * τ)) (hH : |χ - χ'| + 2 * d / κ ≤ 1) :
    |tt 0 - tt' 0| ≤ cT K κ * (|χ - χ'| + 2 * d / κ) := by
  have := h.tt_sub_rep h' hκ hK hd0 hd hH le_rfl
  simpa using this

/-- The radius of the uniform estimate. -/
def r0 (K κ : ℝ) : ℝ := cA' K κ * √(cA' K κ) / lamC

lemma r0_pos : 0 < r0 K κ := by
  unfold r0; have := cA'_pos (K := K) (κ := κ); have := lamC_pos; positivity

lemma Rep.r0_le (h : Rep ye χ tt q p K κ) (hκ : 0 < κ) (hK : 0 ≤ K) : r0 K κ ≤ tt 0 := by
  have := h.tt_ge hκ hK le_rfl
  simpa [r0] using this

def cV (K κ : ℝ) : ℝ := cP K κ ^ 3 * (cS0 K κ * √(cS0 K κ) / lamC)
def cW (K κ : ℝ) : ℝ := cV K κ / r0 K κ + 1

lemma cV_nonneg (hK : 0 ≤ K) : 0 ≤ cV K κ := by
  have h1 : 0 ≤ cP K κ := by unfold cP; have := cA'_pos (K := K) (κ := κ);
                              have := Kb_nonneg; positivity
  have := cS0_nonneg (κ := κ) hK; have := lamC_pos
  unfold cV; positivity

/-- Velocity bound at every time in `[r0 exp (λ τ), tt 0]`. -/
lemma Rep.vel_le_of (h : Rep ye χ tt q p K κ) (hκ : 0 < κ) (hK : 0 ≤ K) {τ ξ : ℝ}
    (hξ : r0 K κ * Real.exp (lamC * τ) ≤ ξ) (hξ1 : ξ ≤ tt 0) (i : Fin 3) :
    ‖p ξ i‖ ≤ cW K κ * Real.exp (-(√6 / 2 * τ)) := by
  have ha := r0_pos (K := K) (κ := κ)
  have hξ0 : 0 < ξ := lt_of_lt_of_le (by positivity) hξ
  have hc := h.vel_cube hκ hK hξ0 hξ1 i
  by_contra hlt
  push Not at hlt
  set E := Real.exp (-(√6 / 2 * τ))
  set W := cW K κ
  have hV := cV_nonneg (κ := κ) hK
  have hW1 : 1 ≤ W := by unfold W cW; have := div_nonneg hV ha.le; linarith
  have hWE : 0 ≤ W * E := by positivity
  have h1 : (W * E) ^ 3 < ‖p ξ i‖ ^ 3 := pow_lt_pow_left₀ hlt hWE (by norm_num)
  have h2 : (W * E) ^ 3 * ξ < ‖p ξ i‖ ^ 3 * ξ := mul_lt_mul_of_pos_right h1 hξ0
  have h3 : (W * E) ^ 3 * (r0 K κ * Real.exp (lamC * τ)) ≤ (W * E) ^ 3 * ξ :=
    mul_le_mul_of_nonneg_left hξ (by positivity)
  have h4 : (W * E) ^ 3 * (r0 K κ * Real.exp (lamC * τ)) = W ^ 3 * r0 K κ := by
    have := cube_exp τ
    calc (W * E) ^ 3 * (r0 K κ * Real.exp (lamC * τ))
        = W ^ 3 * r0 K κ * (E ^ 3 * Real.exp (lamC * τ)) := by ring
      _ = _ := by rw [this, mul_one]
  have h5 : W * r0 K κ ≤ W ^ 3 * r0 K κ := by
    have : W ≤ W ^ 3 := by
      have h7 : 1 ≤ W ^ 2 := one_le_pow₀ hW1
      have h8 : W ^ 3 = W * W ^ 2 := by ring
      rw [h8]; nlinarith
    exact mul_le_mul_of_nonneg_right this ha.le
  have h6 : W * r0 K κ = cV K κ + r0 K κ := by
    unfold W cW; field_simp
  have : cV K κ < cV K κ := by
    calc cV K κ < W * r0 K κ := by linarith
      _ ≤ _ := h5
      _ = _ := h4.symm
      _ ≤ _ := h3
      _ < _ := h2
      _ ≤ cV K κ := hc
  exact lt_irrefl _ this

def cQ (K κ : ℝ) : ℝ :=
  (cW K κ * cT K κ + Kb * cD K κ) / r0 K κ ^ ((2 : ℝ) / 3)

/-- Positions at equal physical time `t ∈ (0, r0]`. -/
theorem Rep.pos_sub_time (h : Rep ye χ tt q p K κ) (h' : Rep ye' χ' tt' q' p' K κ)
    (hκ : 0 < κ) (hK : 0 ≤ K) (hd0 : 0 ≤ d)
    (hd : ∀ τ ≤ 0, ‖ye τ - ye' τ‖ ≤ d * Real.exp (κ * τ)) (hH : |χ - χ'| + 2 * d / κ ≤ 1)
    {t : ℝ} (ht : t ∈ Ioc 0 (r0 K κ)) (i : Fin 3) :
    ‖q t i - q' t i‖ ≤ cQ K κ * (|χ - χ'| + 2 * d / κ) * t ^ ((2 : ℝ) / 3) := by
  set H := |χ - χ'| + 2 * d / κ
  have hH0 : 0 ≤ H := by unfold H; positivity
  have ha := r0_pos (K := K) (κ := κ)
  obtain ⟨τ, hτ, rfl⟩ := h'.exists_tau ht.1 (ht.2.trans (h'.r0_le hκ hK))
  have hlo : r0 K κ * Real.exp (lamC * τ) ≤ tt τ := by
    have := h.tt_ge hκ hK hτ; simpa [r0] using this
  have hlo' : r0 K κ * Real.exp (lamC * τ) ≤ tt' τ := by
    have := h'.tt_ge hκ hK hτ; simpa [r0] using this
  have hup : tt τ ≤ tt 0 := h.mono.monotoneOn hτ (mem_Iic.2 (le_refl (0 : ℝ))) hτ
  have hup' : tt' τ ≤ tt 0 := ht.2.trans (h.r0_le hκ hK)
  set E := Real.exp (-(√6 / 2 * τ))
  have hseg : ∀ x ∈ uIcc (tt' τ) (tt τ), r0 K κ * Real.exp (lamC * τ) ≤ x ∧ x ≤ tt 0 := by
    intro x hx
    rcases le_total (tt' τ) (tt τ) with hle | hle
    · rw [uIcc_of_le hle] at hx; exact ⟨hlo'.trans hx.1, hx.2.trans hup⟩
    · rw [uIcc_of_ge hle] at hx; exact ⟨hlo.trans hx.1, hx.2.trans hup'⟩
  have hmv : ‖q (tt' τ) i - q (tt τ) i‖ ≤ cW K κ * E * |tt' τ - tt τ| := by
    refine mvt_uIcc (f := fun s => q s i) (f' := fun s => p s i) (fun x hx => ?_)
      (fun x hx => h.vel_le_of hκ hK (hseg x hx).1 (hseg x hx).2 i)
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) (hseg x hx).1
    exact (h.newton x hx0).2.1 i
  have htt := h.tt_sub_rep h' hκ hK hd0 hd hH hτ
  rw [abs_sub_comm] at htt
  have hW0 : 0 ≤ cW K κ := by
    unfold cW; have := cV_nonneg (κ := κ) hK; positivity
  have h1 : ‖q (tt' τ) i - q (tt τ) i‖ ≤ cW K κ * cT K κ * H * Real.exp (√6 * τ) := by
    refine hmv.trans ?_
    have := mul_le_mul_of_nonneg_left htt (by positivity : 0 ≤ cW K κ * E)
    refine this.trans (le_of_eq ?_)
    rw [← exp_half_lam]; ring
  have h2 := h.pos_sub_matched h' hκ hK hd0 hd hH hτ i
  have h3 : ‖q (tt' τ) i - q' (tt' τ) i‖
      ≤ (cW K κ * cT K κ + Kb * cD K κ) * H * Real.exp (√6 * τ) := by
    have e : q (tt' τ) i - q' (tt' τ) i = (q (tt' τ) i - q (tt τ) i) + (q (tt τ) i - q' (tt' τ) i) := by
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith
  -- `exp (√6 τ) ≤ (t / r0)^(2/3)`
  have hT0 : 0 < tt' τ := h'.pos τ hτ
  have h4 : Real.exp (√6 * τ) ≤ tt' τ ^ ((2 : ℝ) / 3) / r0 K κ ^ ((2 : ℝ) / 3) := by
    have e1 : Real.exp (√6 * τ) = Real.exp (lamC * τ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.exp_mul]; congr 1; unfold lamC; ring
    have e2 : Real.exp (lamC * τ) ≤ tt' τ / r0 K κ := by
      rw [le_div_iff₀ ha]; linarith
    rw [e1, ← Real.div_rpow hT0.le ha.le]
    exact Real.rpow_le_rpow (Real.exp_pos _).le e2 (by norm_num)
  have hc0 : 0 ≤ cW K κ * cT K κ + Kb * cD K κ := by
    have : 0 ≤ cT K κ := by
      unfold cT; have := cD_nonneg hK hκ; have := lamC_pos; positivity
    have := cD_nonneg hK hκ; have := Kb_nonneg; positivity
  refine h3.trans ?_
  have := mul_le_mul_of_nonneg_left h4 (mul_nonneg hc0 hH0)
  refine this.trans (le_of_eq ?_)
  unfold cQ; ring

end Two

end

end CollinearScattering.CollisionEstimates
