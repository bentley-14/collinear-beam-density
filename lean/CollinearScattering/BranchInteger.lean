import CollinearScattering.ChartIdentities
import CollinearScattering.CertificateRanges

/-!
# The branch integer `hmod` of `CertificateRanges.chain_range`

`chain_range` needs `hmod : ∀ k ≤ K, ∃ n : ℤ, ∀ x ∈ P k, c k x = S k x + n * (2π)`: on each piece
the angle that the code encloses, `c`, differs from the Lean segment sum `S` by one integer
multiple of `2π`. This file proves it from the chart algebra, the branch checks of the code and
continuity hypotheses of the same kind as those of `RotationContinuityChain`.

## What the code computes (numerics/validated)

The 7th state coordinate is an angle; every segment starts it at 0 (`all_segments`), and
`psi[i]` (`assemble`) encloses its value at the end of segment `i`:
* in the chart of red.py it is `ψ = arg Z₁` with `ψ' = Im β₁` (red.py);
* in the regular chart it is `φ = arg Z2'` with `Dφ = |ξ|² Im ν` (lc.py): the argument of
  the normalized Jacobi vector of the third body, not of `Z₁`;
* at a change red to regular, `φ = ψ + arg D2` (jets.py `to_lc_jets`), at a change regular to red
  `ψ = φ + arg E1` (`from_lc_jets`), where `arg` is `cjarg`: `arg z = [alo, ahi] + arctan(Im(z conj
  g)/Re(z conj g))` for the reference number `g` of `layout` (krawczyk.py), whose argument is
  enclosed by `[alo, ahi] ∋ arg g + 2π k` (`k` from `argc`), with the check `Re(z conj g) > 0` over
  the box (else the segment fails). This real number is `codeArg g k z`.

So on a regular segment the code's increment is `∫ |ξ|² Im ν ds` (`codeIntegrand`), while the Lean
increment `∫_0^d γ t 3 dt` is `∫ θ · b ∘ fromLC ds` (`leanIntegrand`, `lc_segment_angle`).

## The code's angle on a Levi-Civita segment

On a Levi-Civita segment the code's `psi[i]` is the change of `arg Z2'`, not of `arg Z₁`; it is not
congruent to the Lean increment modulo `2π`, segment by segment. The difference is the continuous
change of `arg E1` along the segment (`lc_angle`: `θ β₁ = |ξ|² ν + E1'/E1`), and it telescopes
with the two chart-change terms `arg D2 = -arg E1` (entry, `D2 E1 = 1` on the chart) and `arg E1`
(exit). Only the sum over a whole regular excursion, hence over the chain, agrees with the Lean sum
modulo `2π`. `chain_range` uses only the sum. A statement that relates the enclosures `psi[i]` of
single Levi-Civita segments to Lean angles therefore holds for the sum, not per segment.

## Results

* `codeArg_coe`: `codeArg g k z ≡ arg z (mod 2π)` under the branch check.
* `D2_fromLC_mul`, `arg_D2_fromLC`: `D2(ζ) E1(ξ) = 1`, so `arg D2 ≡ -arg E1`, for the three pair
  matrices (`PairInvolution`; `pairInvolution_pair23`).
* `lc_alg`, `lc_alg_im`: `θ β₁ - |ξ|² ν = E1'/E1` along the regularized field (no energy relation
  needed).
* `lc_angle`: on one regularized segment, `∫_a^s leanIntegrand - ∫_a^s codeIntegrand` is a
  continuous determination of the change of `arg E1`: `E1(y s) = r E1(y a) exp(i (...))`, `r > 0`.
  As `Z₁ = E1 Z2'` and the code's `φ` is a continuous argument of `Z2'`, `∫_a^s leanIntegrand` is
  the change of the continuous argument `φ + arg E1` of `Z₁`. `lc_angle_mod`: modulo `2π`,
  `∫ leanIntegrand ≡ ∫ codeIntegrand + arg E1(end) - arg E1(start)`.
* `lc_segment_angle`: `ChartIdentities.lc_segment'` with, in addition,
  `∫_0^d γ t 3 = ∫_{s₀}^{s₁} leanIntegrand pair23 (y s) ds` (change of variables `t = τ(s)`).
* `orbit_mod`: for one orbit, `∑ code i = ∑ lean i + n · 2π`.
* `BranchFamily.continuousOn_diff`: `σ ↦ ∑ code - ∑ lean` is continuous on the parameter
  interval; `BranchFamily.piece_mod`: one integer for the piece (`hmod_of_pointwise`).
* `chain_hmod`: `hmod` in exactly the form of `chain_range`.

## Hypotheses and what supplies them (fields of `BranchFamily`, arguments of `orbit_mod`)

* `lc`, `pr`, `T`, `g`, `kb`, `h0`, `hN`: the layout of the interval (`kind`, `pair`, `dts`, the
  references `refs` and the branch integer of `layout`); the first and last nodes are in the chart
  of red.py (the end rows use `Gjet` and red coordinates). `hpr`: proved for `pair23`
  (`pairInvolution_pair23`); the other two pairs satisfy it by the same two scalar identities.
* `hRR` (red segment, `code = lean`): exact tick clock, `d i = 0.25`, the same
  field and `ψ' = Im β₁` (red.py). This is a hypothesis: it expresses the identity of red.py's
  field with `fieldVec` and the meaning of the code's 7th coordinate.
* `hRL`, `hLR` (chart changes): the meaning of `psi` (jets.py `to_lc_jets` / `from_lc_jets`, read
  above); the branch checks `0 < Re(z conj g)` are the `hr0 > 0` test of `cjarg`, done over the box
  (stored: every segment of a passing interval returned code 0); `x (i+1) = fromLC (ynode (i+1))`
  is the identification of the Lean node with the chart image of the code's node (see the
  `RotationContinuityChain` header, `hxc`); `E1 ≠ 0` at the node is implied by the code's
  `cjinv` check on `E1` (`from_lc_jets`) / `D2` (`to_lc_jets`).
* `hLC`: `LCFlow` is the regularized solution with `ξ, E1 ≠ 0` (the hypotheses of
  `lc_segment'`, collision-freeness `|ξ|² > 0` printed by the verifier); the Lean
  increment is `∫ leanIntegrand` by `lc_segment_angle` when `γ i` is the piece it constructs.
* `hLL`: the flow end is the next node (Krawczyk equations; with `mono`, `exact_form_of_code_form`),
  the code's increment is `∫ codeIntegrand` (lc.py, last row of `field_lc`).
* `hxc`: continuity of the Krawczyk solution map in `σ` (the hypothesis `hxc` of
  `RotationContinuityChain`).
* `hyc`: joint continuity of the regularized flow in `(σ, s)`: continuous dependence on the
  initial value (Gronwall for the smooth regularized field on `ξ, E1, L± ≠ 0`), the same source as
  `hdc` of `RotationContinuityChain`. Proved as `LCFlowContinuity.hyc_of_flow`.
* `chain_hmod`: `hP` (pieces are images of the parameter intervals, as in
  `RotationContinuityChain.chain_pieces`), `hc`, `hS` (the meaning of `c` and `S`).
-/

namespace CollinearScattering.BranchInteger

open Set MeasureTheory ComplexConjugate
open scoped Real
open CollinearScattering.Reduced CollinearScattering.CertificateChart
  CollinearScattering.ChartIdentities

/-! ### Definitions: the two integrands, the code's argument, the chart change of the angle -/

/-- `ζ = x + i y` of a reduced state vector (coordinates 0, 1). -/
def zetaV (x : Fin 6 → ℝ) : ℂ := ⟨x 0, x 1⟩

/-- `D2 = c21 + c22 ζ` (lc.py, jets.py `to_lc_jets`). -/
def D2 (c : PairMatrix) (x : Fin 6 → ℝ) : ℂ := (c.c21 : ℂ) + (c.c22 : ℂ) * zetaV x

/-- `β₁` of `fromLC c y` as a complex number: `m' (2 c11 ω / conj ξ + c12 ν) / E1`. -/
noncomputable def beta1LC (c : PairMatrix) (y : Fin 6 → ℝ) : ℂ :=
  (mPrime y : ℂ) * (2 * (c.c11 : ℂ) * om y / conj (xi y) + (c.c12 : ℂ) * nu y) / E1 c y

lemma fromLC_three (c : PairMatrix) (y : Fin 6 → ℝ) : fromLC c y 3 = (beta1LC c y).im := rfl

/-- The Lean integrand on a Levi-Civita segment, in regularized time: `θ · b ∘ fromLC`, so that
`∫ leanIntegrand (y s) ds` is the integral of coordinate 3 (`b = Im β₁`) in reduced time. -/
noncomputable def leanIntegrand (c : PairMatrix) (y : Fin 6 → ℝ) : ℝ := thetaLC y * fromLC c y 3

/-- The code's angle rate in the regular chart: `D φ = |ξ|² Im ν` (lc.py, last row of
`field_lc`), with `φ = arg Z2'`. -/
noncomputable def codeIntegrand (y : Fin 6 → ℝ) : ℝ := Complex.normSq (xi y) * (nu y).im

/-- **The code's argument** (jets.py `cjarg`, krawczyk.py `layout`): for a reference number `g`
(the floating point `h` of `layout`) whose argument is enclosed, after the branch shift of
`layout`, by `[alo, ahi] ∋ arg g + 2π k` (`k = round((argc - mid) / 2π)`, `k = 0` without `argc`),
the argument of `z` is the real number `arg g + 2π k + arctan (Im (z conj g) / Re (z conj g))`;
`cjarg` fails unless `Re (z conj g) > 0` on the whole box (and `|Im/Re| ≤ 1/2`). -/
noncomputable def codeArg (g : ℂ) (k : ℤ) (z : ℂ) : ℝ :=
  Complex.arg g + k * (2 * π) + Real.arctan ((z * conj g).im / (z * conj g).re)

/-- A pair matrix that is a symmetric orthogonal involution in the sense needed for the chart
change of the angle: `c21 c11 + c22 c21 = 0` and `c21 c12 + c22² = 1` (all three pairs of
lc.py). Then `D2(ζ) E1(ξ) = 1` on the chart. -/
def PairInvolution (c : PairMatrix) : Prop :=
  c.c21 * c.c11 + c.c22 * c.c21 = 0 ∧ c.c21 * c.c12 + c.c22 * c.c22 = 1

lemma pairInvolution_pair23 : PairInvolution pair23 := by
  have h := S3_sq
  simp only [PairInvolution, pair23]
  constructor <;> nlinarith [h]

/-! ### The code's argument is an argument -/

lemma coe_int_mul_two_pi (k : ℤ) : (((k : ℝ) * (2 * π) : ℝ) : Real.Angle) = 0 := by
  rw [← zsmul_eq_mul, Real.Angle.coe_zsmul, Real.Angle.coe_two_pi, smul_zero]

lemma arg_eq_arctan {w : ℂ} (h : 0 < w.re) : Complex.arg w = Real.arctan (w.im / w.re) := by
  have hb : |Complex.arg w| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h)
  rw [← Complex.tan_arg, Real.arctan_tan (by linarith [neg_abs_le (Complex.arg w)])
    (by linarith [le_abs_self (Complex.arg w)])]

/-- **The code's argument is congruent to the argument modulo `2π`** whenever the branch check
`Re (z conj g) > 0` of `cjarg` holds. -/
theorem codeArg_coe {g z : ℂ} (k : ℤ) (h : 0 < (z * conj g).re) :
    (codeArg g k z : Real.Angle) = Complex.arg z := by
  have hw : z * conj g ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at h; exact lt_irrefl 0 h
  have hz : z ≠ 0 := left_ne_zero_of_mul hw
  have hg' : conj g ≠ 0 := right_ne_zero_of_mul hw
  have hg : g ≠ 0 := fun h0 => hg' (by rw [h0, map_zero])
  unfold codeArg
  rw [← arg_eq_arctan h, Real.Angle.coe_add, Real.Angle.coe_add, coe_int_mul_two_pi,
    Complex.arg_mul_coe_angle hz hg', Complex.arg_conj_coe_angle]
  abel

/-- `ζ` of `fromLC c y` is `E2/E1`. -/
lemma zetaV_fromLC (c : PairMatrix) (y : Fin 6 → ℝ) : zetaV (fromLC c y) = E2 c y / E1 c y :=
  Complex.ext (by simp [zetaV, fromLC, vecC]) (by simp [zetaV, fromLC, vecC])

/-- **The chart change of the angle.** On the chart, `D2(ζ) · E1(ξ) = 1`. -/
lemma D2_fromLC_mul {c : PairMatrix} (hc : PairInvolution c) {y : Fin 6 → ℝ}
    (hE : E1 c y ≠ 0) : D2 c (fromLC c y) * E1 c y = 1 := by
  have h1 : (c.c21 : ℂ) * c.c11 + c.c22 * c.c21 = 0 := by exact_mod_cast hc.1
  have h2 : (c.c21 : ℂ) * c.c12 + c.c22 * c.c22 = 1 := by exact_mod_cast hc.2
  rw [D2, zetaV_fromLC]
  have e : ((c.c21 : ℂ) + c.c22 * (E2 c y / E1 c y)) * E1 c y = c.c21 * E1 c y + c.c22 * E2 c y := by
    field_simp
  rw [e, E1, E2]
  linear_combination xi y ^ 2 * h1 + h2

/-- `arg D2(ζ) ≡ - arg E1(ξ)` on the chart. -/
lemma arg_D2_fromLC {c : PairMatrix} (hc : PairInvolution c) {y : Fin 6 → ℝ}
    (hE : E1 c y ≠ 0) :
    (Complex.arg (D2 c (fromLC c y)) : Real.Angle) = -(Complex.arg (E1 c y) : Real.Angle) := by
  rw [eq_inv_of_mul_eq_one_left (D2_fromLC_mul hc hE), Complex.arg_inv_coe_angle]

/-! ### The angle identity on one Levi-Civita segment -/

lemma mPrime_pos (y : Fin 6 → ℝ) : 0 < mPrime y := Real.rpow_pos_of_pos (by positivity) _

/-- **The integrand identity** (complex form). With `ξ' = xi (fieldLC y)` the regularized
velocity of `ξ` and `E1' = c11 · 2 ξ ξ'`: `θ β₁ - |ξ|² ν = E1' / E1`. -/
lemma lc_alg (c : PairMatrix) {y : Fin 6 → ℝ} (hxi : xi y ≠ 0) (hE : E1 c y ≠ 0) :
    (thetaLC y : ℂ) * beta1LC c y - (Complex.normSq (xi y) : ℂ) * nu y
      = (c.c11 : ℂ) * (2 * xi y * xi (fieldLC y)) / E1 c y := by
  have hm : (mPrime y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mPrime_pos y).ne'
  have hx' : conj (xi y) ≠ 0 := (map_ne_zero _).mpr hxi
  rw [thetaLC_C, xi_fieldLC, ofReal_normSq_C, beta1LC]
  have e : E1 c y = (c.c11 : ℂ) * xi y ^ 2 + c.c12 := rfl
  field_simp
  rw [e]
  ring

/-- **The integrand identity** (real form): `leanIntegrand - codeIntegrand = Im (E1' / E1)`. -/
lemma lc_alg_im (c : PairMatrix) {y : Fin 6 → ℝ} (hxi : xi y ≠ 0) (hE : E1 c y ≠ 0) :
    leanIntegrand c y - codeIntegrand y
      = ((c.c11 : ℂ) * (2 * xi y * xi (fieldLC y)) / E1 c y).im := by
  rw [← lc_alg c hxi hE, leanIntegrand, codeIntegrand, fromLC_three]
  simp [Complex.sub_im, Complex.mul_im]

lemma continuous_xi : Continuous xi := by
  have e : xi = fun y => ((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I :=
    funext fun y => Complex.mk_eq_add_mul_I _ _
  rw [e]
  exact (Complex.continuous_ofReal.comp (continuous_apply 0)).add
    ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul continuous_const)

lemma continuous_om : Continuous om := by
  have e : om = fun y => ((y 2 : ℝ) : ℂ) + ((y 3 : ℝ) : ℂ) * Complex.I :=
    funext fun y => Complex.mk_eq_add_mul_I _ _
  rw [e]
  exact (Complex.continuous_ofReal.comp (continuous_apply 2)).add
    ((Complex.continuous_ofReal.comp (continuous_apply 3)).mul continuous_const)

lemma continuous_nu : Continuous nu := by
  have e : nu = fun y => ((y 4 : ℝ) : ℂ) + ((y 5 : ℝ) : ℂ) * Complex.I :=
    funext fun y => Complex.mk_eq_add_mul_I _ _
  rw [e]
  exact (Complex.continuous_ofReal.comp (continuous_apply 4)).add
    ((Complex.continuous_ofReal.comp (continuous_apply 5)).mul continuous_const)

lemma continuous_zetaV : Continuous zetaV := by
  have e : zetaV = fun y => ((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I :=
    funext fun y => Complex.mk_eq_add_mul_I _ _
  rw [e]
  exact (Complex.continuous_ofReal.comp (continuous_apply 0)).add
    ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul continuous_const)

lemma continuous_D2 (c : PairMatrix) : Continuous (D2 c) :=
  continuous_const.add (continuous_const.mul continuous_zetaV)

lemma continuous_E1 (c : PairMatrix) : Continuous (E1 c) :=
  (continuous_const.mul (continuous_xi.pow 2)).add continuous_const

lemma continuous_mPrime : Continuous mPrime :=
  (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4)).comp
    (continuous_const.add ((Complex.continuous_normSq.comp continuous_xi).pow 2))

lemma continuous_thetaLC : Continuous thetaLC :=
  (Complex.continuous_normSq.comp continuous_xi).div continuous_mPrime
    (fun y => (mPrime_pos y).ne')

lemma continuous_codeIntegrand : Continuous codeIntegrand :=
  (Complex.continuous_normSq.comp continuous_xi).mul (Complex.continuous_im.comp continuous_nu)

lemma continuousAt_leanIntegrand (c : PairMatrix) {y : Fin 6 → ℝ} (hxi : xi y ≠ 0)
    (hE : E1 c y ≠ 0) : ContinuousAt (leanIntegrand c) y := by
  have hx' : conj (xi y) ≠ 0 := (map_ne_zero _).mpr hxi
  have hb : ContinuousAt (beta1LC c) y := by
    unfold beta1LC
    refine ContinuousAt.div ?_ (continuous_E1 c).continuousAt hE
    refine (Complex.continuous_ofReal.comp continuous_mPrime).continuousAt.mul ?_
    refine ContinuousAt.add ?_ (continuous_const.mul continuous_nu).continuousAt
    exact (continuous_const.mul continuous_om).continuousAt.div
      (Complex.continuous_conj.comp continuous_xi).continuousAt hx'
  have e : leanIntegrand c = fun y => thetaLC y * (beta1LC c y).im := rfl
  rw [e]
  exact continuous_thetaLC.continuousAt.mul (Complex.continuous_im.continuousAt.comp hb)

/-- **One Levi-Civita segment: the Lean angle is a continuous determination of the change of
`arg Z₁`.** Let `y` solve the regularized field on an open convex `J ⊇ [a, b]` with `ξ, E1 ≠ 0`.
For `s ∈ [a, b]`, the difference `∫_a^s leanIntegrand - ∫_a^s codeIntegrand` is a continuous
determination of the change of `arg E1(y ·)` from `a` to `s`:
`E1(y s) = r · E1(y a) · exp(i (∫_a^s leanIntegrand - ∫_a^s codeIntegrand))` with `r > 0`.
Since `Z₁ = E1 · Z2'` (lc.py: `Z₁ = c11 Z1' + c12 Z2'`, `Z1' = ξ² Z2'`) and the code's `φ` with
`Dφ = codeIntegrand` is a continuous argument of `Z2'`, `∫_a^s leanIntegrand` is the change of the
continuous argument `φ + (continuous arg E1)` of `Z₁`. -/
theorem lc_angle (c : PairMatrix) {y : ℝ → Fin 6 → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hc : Convex ℝ J) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J)
    (hy : ∀ s ∈ J, HasDerivAt y (fieldLC (y s)) s)
    (hxi : ∀ s ∈ J, xi (y s) ≠ 0) (hE : ∀ s ∈ J, E1 c (y s) ≠ 0) :
    ∀ s ∈ Icc a b, ∃ r : ℝ, 0 < r ∧ E1 c (y s) = (r : ℂ) * E1 c (y a) *
      Complex.exp ((((∫ σ in a..s, leanIntegrand c (y σ)) - ∫ σ in a..s, codeIntegrand (y σ) : ℝ)
        : ℂ) * Complex.I) := by
  have ha : a ∈ J := hsub (left_mem_Icc.mpr hab)
  have hyc : ContinuousOn y J := fun s hs => (hy s hs).continuousAt.continuousWithinAt
  have hA : ContinuousOn (fun s => leanIntegrand c (y s)) J := fun s hs =>
    ((continuousAt_leanIntegrand c (hxi s hs) (hE s hs)).comp (hy s hs).continuousAt).continuousWithinAt
  have hB : ContinuousOn (fun s => codeIntegrand (y s)) J :=
    continuous_codeIntegrand.comp_continuousOn hyc
  set F : ℝ → ℝ := fun s => leanIntegrand c (y s) - codeIntegrand (y s) with hFdef
  have hF : ContinuousOn F J := hA.sub hB
  have hint : ∀ s ∈ J, IntervalIntegrable F volume a s := fun s hs =>
    (hF.mono (hc.ordConnected.uIcc_subset ha hs)).intervalIntegrable
  have hD : ∀ s ∈ J, HasDerivAt (fun u => ∫ σ in a..u, F σ) (F s) s := fun s hs =>
    intervalIntegral.integral_hasDerivAt_right (hint s hs) (hF.stronglyMeasurableAtFilter hJ s hs)
      (hF.continuousAt (hJ.mem_nhds hs))
  set f : ℝ → ℂ := fun s => E1 c (y s) with hfdef
  have hf : ∀ s ∈ J, HasDerivAt f ((c.c11 : ℂ) * (2 * xi (y s) * xi (fieldLC (y s)))) s :=
    fun s hs => hasDerivAt_E1 c (hasDerivAt_xi (hy s hs))
  set ℓ : ℝ → ℝ := fun u => Real.log (Complex.normSq (f u)) / 2 with hℓdef
  have hℓ : ∀ s ∈ J, HasDerivAt ℓ
      (((((c.c11 : ℂ) * (2 * xi (y s) * xi (fieldLC (y s)))) * conj (f s)
        + f s * conj ((c.c11 : ℂ) * (2 * xi (y s) * xi (fieldLC (y s))))).re
        / Complex.normSq (f s)) / 2) s := fun s hs =>
    ((ChartIdentities.hasDerivAt_normSq (hf s hs)).log (Complex.normSq_pos.mpr (hE s hs)).ne').div_const 2
  set H : ℝ → ℂ := fun u => f u * Complex.exp (-(((ℓ u : ℝ) : ℂ)
    + ((∫ σ in a..u, F σ : ℝ) : ℂ) * Complex.I)) with hHdef
  have hH : ∀ s ∈ J, HasDerivAt H 0 s := by
    intro s hs
    have h1 := (((hℓ s hs).ofReal_comp).add (((hD s hs).ofReal_comp).mul_const Complex.I)).neg.cexp
    have h2 := (hf s hs).mul h1
    convert h2 using 1
    all_goals try rfl
    set N : ℂ := (c.c11 : ℂ) * (2 * xi (y s) * xi (fieldLC (y s))) with hN
    have hfs : f s ≠ 0 := hE s hs
    have hfc : conj (f s) ≠ 0 := (map_ne_zero _).mpr hfs
    have hFs : F s = (N / f s).im := lc_alg_im c (hxi s hs) (hE s hs)
    have key : N = f s * ((((N * conj (f s) + f s * conj N).re / Complex.normSq (f s) / 2 : ℝ) : ℂ)
        + ((F s : ℝ) : ℂ) * Complex.I) := by
      rw [hFs, Complex.im_eq_sub_conj, map_div₀]
      push_cast
      rw [re_cast, ofReal_normSq_C]
      field_simp
      ring_nf
    linear_combination (-Complex.exp (-(((ℓ s : ℝ) : ℂ)
      + ((∫ σ in a..s, F σ : ℝ) : ℂ) * Complex.I))) * key
  have hconst : ∀ s ∈ Icc a b, H s = H a :=
    constant_of_has_deriv_right_zero (fun u hu => (hH u (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu => (hH u (hsub (Ico_subset_Icc_self hu))).hasDerivWithinAt)
  intro s hs
  have hsJ : s ∈ J := hsub hs
  refine ⟨Real.exp (ℓ s - ℓ a), Real.exp_pos _, ?_⟩
  have hsplit : (∫ σ in a..s, F σ) = (∫ σ in a..s, leanIntegrand c (y σ))
      - ∫ σ in a..s, codeIntegrand (y σ) :=
    intervalIntegral.integral_sub ((hA.mono (hc.ordConnected.uIcc_subset ha hsJ)).intervalIntegrable)
      ((hB.mono (hc.ordConnected.uIcc_subset ha hsJ)).intervalIntegrable)
  rw [← hsplit]
  have hHs := hconst s hs
  simp only [hHdef, intervalIntegral.integral_same, Complex.ofReal_zero, zero_mul, add_zero] at hHs
  have hexp : Complex.exp (-(((ℓ s : ℝ) : ℂ) + ((∫ σ in a..s, F σ : ℝ) : ℂ) * Complex.I))
      * Complex.exp (((ℓ s : ℝ) : ℂ) + ((∫ σ in a..s, F σ : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc f s = f s * Complex.exp (-(((ℓ s : ℝ) : ℂ) + ((∫ σ in a..s, F σ : ℝ) : ℂ) * Complex.I))
        * Complex.exp (((ℓ s : ℝ) : ℂ) + ((∫ σ in a..s, F σ : ℝ) : ℂ) * Complex.I) := by
          rw [mul_assoc, hexp, mul_one]
    _ = f a * Complex.exp (-((ℓ a : ℝ) : ℂ))
        * Complex.exp (((ℓ s : ℝ) : ℂ) + ((∫ σ in a..s, F σ : ℝ) : ℂ) * Complex.I) := by
          rw [hHs]
    _ = ((Real.exp (ℓ s - ℓ a) : ℝ) : ℂ) * f a
        * Complex.exp (((∫ σ in a..s, F σ : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.ofReal_exp, mul_comm _ (f a), mul_assoc, mul_assoc, ← Complex.exp_add,
            ← Complex.exp_add]
          congr 2
          push_cast
          ring

lemma arg_exp_mul_I_coe (θ : ℝ) :
    (Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) : Real.Angle) = θ := by
  rw [Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod]

/-- **One Levi-Civita segment, modulo `2π`.** With the hypotheses of `lc_angle`:
`∫_a^b leanIntegrand ≡ ∫_a^b codeIntegrand + arg E1(y b) - arg E1(y a)` modulo `2π`. -/
theorem lc_angle_mod (c : PairMatrix) {y : ℝ → Fin 6 → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hc : Convex ℝ J) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J)
    (hy : ∀ s ∈ J, HasDerivAt y (fieldLC (y s)) s)
    (hxi : ∀ s ∈ J, xi (y s) ≠ 0) (hE : ∀ s ∈ J, E1 c (y s) ≠ 0) :
    ((∫ s in a..b, leanIntegrand c (y s) : ℝ) : Real.Angle)
      = ((∫ s in a..b, codeIntegrand (y s) : ℝ) : Real.Angle)
        + Complex.arg (E1 c (y b)) - Complex.arg (E1 c (y a)) := by
  obtain ⟨r, hr, he⟩ := lc_angle c hJ hc hab hsub hy hxi hE b (right_mem_Icc.mpr hab)
  have ha : E1 c (y a) ≠ 0 := hE a (hsub (left_mem_Icc.mpr hab))
  have hra : (r : ℂ) * E1 c (y a) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') ha
  rw [he, Complex.arg_mul_coe_angle hra (Complex.exp_ne_zero _), Complex.arg_real_mul _ hr,
    arg_exp_mul_I_coe]
  have e : (∫ s in a..b, leanIntegrand c (y s)) = (∫ s in a..b, codeIntegrand (y s))
      + ((∫ s in a..b, leanIntegrand c (y s)) - ∫ s in a..b, codeIntegrand (y s)) := by ring
  rw [e, Real.Angle.coe_add]
  abel_nf

/-! ### One orbit: the code's sum and the Lean sum agree modulo `2π` -/

/-- A solution of the regularized field on a regularized-time interval `[0, T]` inside an open
convex `J`, away from `ξ = 0` and `E1 = 0` (a Levi-Civita flow segment of the code). -/
structure LCFlow (c : PairMatrix) (y : ℝ → Fin 6 → ℝ) (J : Set ℝ) (T : ℝ) : Prop where
  isOpen : IsOpen J
  convex : Convex ℝ J
  nonneg : 0 ≤ T
  sub : Icc 0 T ⊆ J
  sol : ∀ s ∈ J, HasDerivAt y (fieldLC (y s)) s
  xi_ne : ∀ s ∈ J, xi (y s) ≠ 0
  E1_ne : ∀ s ∈ J, E1 c (y s) ≠ 0

lemma LCFlow.angle_mod {c : PairMatrix} {y : ℝ → Fin 6 → ℝ} {J : Set ℝ} {T : ℝ}
    (h : LCFlow c y J T) :
    ((∫ s in (0 : ℝ)..T, leanIntegrand c (y s) : ℝ) : Real.Angle)
      = ((∫ s in (0 : ℝ)..T, codeIntegrand (y s) : ℝ) : Real.Angle)
        + Complex.arg (E1 c (y T)) - Complex.arg (E1 c (y 0)) :=
  lc_angle_mod c h.isOpen h.convex h.nonneg h.sub h.sol h.xi_ne h.E1_ne

/-- Telescoping in `Real.Angle`. -/
lemma angle_telescope (N : ℕ) (code lean : ℕ → ℝ) (e : ℕ → Real.Angle)
    (h : ∀ i < N, ((code i : ℝ) : Real.Angle) = (lean i : Real.Angle) + e (i + 1) - e i) :
    ((∑ i ∈ Finset.range N, code i : ℝ) : Real.Angle)
      = ((∑ i ∈ Finset.range N, lean i : ℝ) : Real.Angle) + e N - e 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Real.Angle.coe_add, Real.Angle.coe_add,
      ih (fun i hi => h i (by omega)), h n (by omega)]
    abel

/-- **One orbit (pointwise statement).** The code's angle `∑ code i` and the Lean segment sum
`∑ lean i` differ by an integer multiple of `2π`.

Data: `N` segments; `lc j` says node `j` is in the regular chart (`kind = 1`), with pair matrix
`pr j` (on a regular segment `i`, the pair of node `i`); `x j` the Lean nodes (reduced
coordinates); `ynode j` the code's regular-chart node values; `y i`, `J i`, `T i` the regularized
flow of a regular segment `i` (`T i` = `dts[i]`); `g i`, `kb i` the reference number and branch
integer of the chart change at the end of segment `i`; `code i` the exact value of the angle
increment that the code encloses on segment `i` (`psi[i]`, krawczyk.py `assemble`), `lean i` the
Lean increment `∫_0^{d i} γ i t 3`.

Hypotheses, by segment type (red = chart of red.py):
* `hRR` red to red: the two increments are equal.
* `hRL` red to regular: the Lean node is the chart image of the code's node, `E1 ≠ 0` there, the
  branch check of `cjarg` holds for `D2` at the end of the red flow, and the code adds
  `codeArg (g i) (kb i) (D2 ζ)` to the red increment (jets.py `to_lc_jets`, `phi = psi + arg D2`).
* `hLC` regular segment: the regularized flow, starting at the code's node, and the Lean
  increment is `∫_0^T leanIntegrand` (`lc_segment_angle`).
* `hLL` regular to regular: the flow ends at the next node (same pair), the code's increment is
  `∫_0^T codeIntegrand` (lc.py).
* `hLR` regular to red: the branch check for `E1` at the end of the flow, and the code's increment
  is `∫_0^T codeIntegrand + codeArg (g i) (kb i) E1` (jets.py `from_lc_jets`, `psi = phi + arg E1`).
* `h0`, `hN`: the first and the last node are in the chart of red.py (the two end conditions). -/
theorem orbit_mod (N : ℕ) (lc : ℕ → Bool) (h0 : lc 0 = false) (hN : lc N = false)
    (pr : ℕ → PairMatrix) (hpr : ∀ j, PairInvolution (pr j)) (g : ℕ → ℂ) (kb : ℕ → ℤ)
    (T : ℕ → ℝ) (x ynode : ℕ → Fin 6 → ℝ) (y : ℕ → ℝ → Fin 6 → ℝ) (J : ℕ → Set ℝ)
    (code lean : ℕ → ℝ)
    (hRR : ∀ i < N, lc i = false → lc (i + 1) = false → code i = lean i)
    (hRL : ∀ i < N, lc i = false → lc (i + 1) = true →
      x (i + 1) = fromLC (pr (i + 1)) (ynode (i + 1)) ∧ E1 (pr (i + 1)) (ynode (i + 1)) ≠ 0 ∧
      0 < (D2 (pr (i + 1)) (x (i + 1)) * conj (g i)).re ∧
      code i = lean i + codeArg (g i) (kb i) (D2 (pr (i + 1)) (x (i + 1))))
    (hLC : ∀ i < N, lc i = true → LCFlow (pr i) (y i) (J i) (T i) ∧ y i 0 = ynode i ∧
      lean i = ∫ s in (0 : ℝ)..T i, leanIntegrand (pr i) (y i s))
    (hLL : ∀ i < N, lc i = true → lc (i + 1) = true →
      y i (T i) = ynode (i + 1) ∧ pr (i + 1) = pr i ∧
      code i = ∫ s in (0 : ℝ)..T i, codeIntegrand (y i s))
    (hLR : ∀ i < N, lc i = true → lc (i + 1) = false →
      0 < (E1 (pr i) (y i (T i)) * conj (g i)).re ∧
      code i = (∫ s in (0 : ℝ)..T i, codeIntegrand (y i s))
        + codeArg (g i) (kb i) (E1 (pr i) (y i (T i)))) :
    ∃ n : ℤ, ∑ i ∈ Finset.range N, code i = ∑ i ∈ Finset.range N, lean i + n * (2 * π) := by
  -- the phase offset of a node: `- arg E1` at regular nodes, `0` at red nodes
  set e : ℕ → Real.Angle := fun j =>
    if lc j = true then -(Complex.arg (E1 (pr j) (ynode j)) : Real.Angle) else 0 with he
  have hseg : ∀ i < N, ((code i : ℝ) : Real.Angle) = (lean i : Real.Angle) + e (i + 1) - e i := by
    intro i hi
    cases h1 : lc i <;> cases h2 : lc (i + 1)
    · -- red to red
      simp only [he, h1, h2, hRR i hi h1 h2]
      simp
    · -- red to regular
      obtain ⟨hx, hE, hpos, hc⟩ := hRL i hi h1 h2
      simp only [he, h1, h2, if_true]
      rw [hc, Real.Angle.coe_add, codeArg_coe _ hpos, hx, arg_D2_fromLC (hpr _) hE]
      simp
    · -- regular to red
      obtain ⟨hfl, hy0, hl⟩ := hLC i hi h1
      obtain ⟨hpos, hc⟩ := hLR i hi h1 h2
      simp only [he, h1, h2, if_true]
      rw [hc, hl, Real.Angle.coe_add, codeArg_coe _ hpos, hfl.angle_mod, hy0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      abel
    · -- regular to regular
      obtain ⟨hfl, hy0, hl⟩ := hLC i hi h1
      obtain ⟨hyT, hp, hc⟩ := hLL i hi h1 h2
      simp only [he, h1, h2, if_true]
      rw [hc, hl, hfl.angle_mod, hy0, hyT, hp]
      abel
  have ht := angle_telescope N code lean e hseg
  have he0 : e 0 = 0 := by simp [he, h0]
  have heN : e N = 0 := by simp [he, hN]
  rw [he0, heN, add_zero, sub_zero, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at ht
  obtain ⟨n, hn⟩ := ht
  exact ⟨n, by linarith only [hn]⟩

/-! ### Continuity in the family parameter -/

/-- A parametric integral over a fixed interval `[0, T]` is continuous on `I` if the integrand is
jointly continuous on `I × [0, T]`. -/
lemma continuousOn_integral_param {I : Set ℝ} {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (I ×ˢ Icc 0 T)) :
    ContinuousOn (fun σ => ∫ s in (0 : ℝ)..T, F σ s) I := by
  rw [continuousOn_iff_continuous_restrict]
  set G : I → ℝ → ℝ := fun σ s => F σ (projIcc 0 T hT s) with hG
  have hmap : Continuous (fun p : I × ℝ => ((p.1 : ℝ), ((projIcc 0 T hT p.2 : Icc 0 T) : ℝ))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have hGc : Continuous (Function.uncurry G) :=
    hF.comp_continuous hmap fun p => ⟨p.1.2, (projIcc 0 T hT p.2).2⟩
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hGc 0 T
  convert h using 1
  all_goals try rfl
  funext σ
  simp only [restrict_apply]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hT] at hs
  simp only [hG, projIcc_of_mem hT hs]

/-- The code's argument depends continuously on `z` where the branch check holds. -/
lemma continuousOn_codeArg {I : Set ℝ} {z : ℝ → ℂ} (hz : ContinuousOn z I) (g : ℂ) (k : ℤ)
    (hpos : ∀ σ ∈ I, 0 < (z σ * conj g).re) :
    ContinuousOn (fun σ => codeArg g k (z σ)) I := by
  unfold codeArg
  have hw : ContinuousOn (fun σ => z σ * conj g) I := hz.mul continuousOn_const
  exact continuousOn_const.add (Real.continuous_arctan.comp_continuousOn
    ((Complex.continuous_im.comp_continuousOn hw).div (Complex.continuous_re.comp_continuousOn hw)
      fun σ hσ => (hpos σ hσ).ne'))

/-! ### One certified piece: one integer -/

/-- **The data of one interval of a chain, as a family over the parameter `σ ∈ I`.** The chart
layout (`N`, `lc`, `pr`, the durations `T`, the references `g`, `kb`) is that of the interval
(`layout` is computed once per interval); nodes, flows and increments depend on `σ`.

Pointwise fields (`hRR` … `hLR`) are those of `orbit_mod` at every `σ ∈ I`; the branch checks
inside `hRL`, `hLR` hold for every `σ` because `cjarg` checks `Re (z conj g) > 0` over the whole
box, which contains every `σ` of the interval. Continuity fields:
* `hxc`: the Lean node after a red-to-regular change depends continuously on `σ` (`hxc` of
  `RotationContinuityChain`: the Krawczyk solution map is continuous).
* `hyc`: the regularized flow of each regular segment depends jointly continuously on
  `(σ, s) ∈ I × [0, T]` (continuous dependence of the regularized flow on its initial value, the
  source named for `hdc` in `RotationContinuityChain`; proved as `LCFlowContinuity.hyc_of_flow`). -/
structure BranchFamily where
  I : Set ℝ
  hI : IsPreconnected I
  hIne : I.Nonempty
  N : ℕ
  lc : ℕ → Bool
  h0 : lc 0 = false
  hN : lc N = false
  pr : ℕ → PairMatrix
  hpr : ∀ j, PairInvolution (pr j)
  g : ℕ → ℂ
  kb : ℕ → ℤ
  T : ℕ → ℝ
  x : ℝ → ℕ → Fin 6 → ℝ
  ynode : ℝ → ℕ → Fin 6 → ℝ
  y : ℝ → ℕ → ℝ → Fin 6 → ℝ
  J : ℝ → ℕ → Set ℝ
  code : ℝ → ℕ → ℝ
  lean : ℝ → ℕ → ℝ
  hRR : ∀ σ ∈ I, ∀ i < N, lc i = false → lc (i + 1) = false → code σ i = lean σ i
  hRL : ∀ σ ∈ I, ∀ i < N, lc i = false → lc (i + 1) = true →
    x σ (i + 1) = fromLC (pr (i + 1)) (ynode σ (i + 1)) ∧
    E1 (pr (i + 1)) (ynode σ (i + 1)) ≠ 0 ∧
    0 < (D2 (pr (i + 1)) (x σ (i + 1)) * conj (g i)).re ∧
    code σ i = lean σ i + codeArg (g i) (kb i) (D2 (pr (i + 1)) (x σ (i + 1)))
  hLC : ∀ σ ∈ I, ∀ i < N, lc i = true → LCFlow (pr i) (y σ i) (J σ i) (T i) ∧
    y σ i 0 = ynode σ i ∧ lean σ i = ∫ s in (0 : ℝ)..T i, leanIntegrand (pr i) (y σ i s)
  hLL : ∀ σ ∈ I, ∀ i < N, lc i = true → lc (i + 1) = true →
    y σ i (T i) = ynode σ (i + 1) ∧ pr (i + 1) = pr i ∧
    code σ i = ∫ s in (0 : ℝ)..T i, codeIntegrand (y σ i s)
  hLR : ∀ σ ∈ I, ∀ i < N, lc i = true → lc (i + 1) = false →
    0 < (E1 (pr i) (y σ i (T i)) * conj (g i)).re ∧
    code σ i = (∫ s in (0 : ℝ)..T i, codeIntegrand (y σ i s))
      + codeArg (g i) (kb i) (E1 (pr i) (y σ i (T i)))
  hxc : ∀ i < N, lc i = false → lc (i + 1) = true → ContinuousOn (fun σ => x σ (i + 1)) I
  hyc : ∀ i < N, lc i = true → ContinuousOn (fun p : ℝ × ℝ => y p.1 i p.2) (I ×ˢ Icc 0 (T i))

namespace BranchFamily

variable (F : BranchFamily)

/-- Pointwise: `orbit_mod` at every parameter. -/
theorem pointwise : ∀ σ ∈ F.I, ∃ n : ℤ, ∑ i ∈ Finset.range F.N, F.code σ i
    = ∑ i ∈ Finset.range F.N, F.lean σ i + n * (2 * π) := fun σ hσ =>
  orbit_mod F.N F.lc F.h0 F.hN F.pr F.hpr F.g F.kb F.T (F.x σ) (F.ynode σ) (F.y σ) (F.J σ)
    (F.code σ) (F.lean σ) (F.hRR σ hσ) (F.hRL σ hσ) (F.hLC σ hσ) (F.hLL σ hσ) (F.hLR σ hσ)

/-- The two regularized-time integrals of a regular segment are continuous in `σ`. -/
lemma continuousOn_integrals {i : ℕ} (hi : i < F.N) (h1 : F.lc i = true) :
    ContinuousOn (fun σ => ∫ s in (0 : ℝ)..F.T i, codeIntegrand (F.y σ i s)) F.I ∧
    ContinuousOn (fun σ => ∫ s in (0 : ℝ)..F.T i, leanIntegrand (F.pr i) (F.y σ i s)) F.I := by
  obtain ⟨σ₀, hσ₀⟩ := F.hIne
  have hT : 0 ≤ F.T i := (F.hLC σ₀ hσ₀ i hi h1).1.nonneg
  have hy := F.hyc i hi h1
  constructor
  · exact continuousOn_integral_param hT (continuous_codeIntegrand.comp_continuousOn hy)
  · apply continuousOn_integral_param hT
    intro p hp
    have hfl := (F.hLC p.1 hp.1 i hi h1).1
    have hs : p.2 ∈ F.J p.1 i := hfl.sub hp.2
    exact ContinuousAt.comp_continuousWithinAt (f := fun p : ℝ × ℝ => F.y p.1 i p.2)
      (g := leanIntegrand (F.pr i))
      (continuousAt_leanIntegrand (F.pr i) (hfl.xi_ne p.2 hs) (hfl.E1_ne p.2 hs)) (hy p hp)

/-- **Continuity of `c - S` on the piece**: each segment contributes a continuous function of
`σ` (zero, a code argument of a continuous node under the branch check, or a difference of
regularized-time integrals of a jointly continuous flow). -/
theorem continuousOn_diff :
    ContinuousOn (fun σ => ∑ i ∈ Finset.range F.N, F.code σ i
      - ∑ i ∈ Finset.range F.N, F.lean σ i) F.I := by
  have e : (fun σ => ∑ i ∈ Finset.range F.N, F.code σ i - ∑ i ∈ Finset.range F.N, F.lean σ i)
      = fun σ => ∑ i ∈ Finset.range F.N, (F.code σ i - F.lean σ i) := by
    funext σ; rw [Finset.sum_sub_distrib]
  rw [e]
  apply continuousOn_finsetSum
  intro i hi
  have hi : i < F.N := Finset.mem_range.mp hi
  cases h1 : F.lc i <;> cases h2 : F.lc (i + 1)
  · -- red to red
    exact continuousOn_const.congr fun σ hσ => by rw [F.hRR σ hσ i hi h1 h2, sub_self]
  · -- red to regular
    have hz : ContinuousOn (fun σ => D2 (F.pr (i + 1)) (F.x σ (i + 1))) F.I :=
      (continuous_D2 _).comp_continuousOn (F.hxc i hi h1 h2)
    refine (continuousOn_codeArg hz (F.g i) (F.kb i)
      fun σ hσ => (F.hRL σ hσ i hi h1 h2).2.2.1).congr fun σ hσ => ?_
    rw [(F.hRL σ hσ i hi h1 h2).2.2.2]
    ring
  · -- regular to red
    obtain ⟨hB, hA⟩ := F.continuousOn_integrals hi h1
    obtain ⟨σ₀, hσ₀⟩ := F.hIne
    have hT : 0 ≤ F.T i := (F.hLC σ₀ hσ₀ i hi h1).1.nonneg
    have hend : ContinuousOn (fun σ => F.y σ i (F.T i)) F.I :=
      (F.hyc i hi h1).comp (continuousOn_id.prodMk continuousOn_const)
        fun σ hσ => ⟨hσ, right_mem_Icc.mpr hT⟩
    have hz : ContinuousOn (fun σ => E1 (F.pr i) (F.y σ i (F.T i))) F.I :=
      (continuous_E1 _).comp_continuousOn hend
    have hc := (hB.add (continuousOn_codeArg hz (F.g i) (F.kb i)
      fun σ hσ => (F.hLR σ hσ i hi h1 h2).1)).sub hA
    refine hc.congr fun σ hσ => ?_
    rw [(F.hLR σ hσ i hi h1 h2).2, (F.hLC σ hσ i hi h1).2.2]
    rfl
  · -- regular to regular
    obtain ⟨hB, hA⟩ := F.continuousOn_integrals hi h1
    refine (hB.sub hA).congr fun σ hσ => ?_
    rw [(F.hLL σ hσ i hi h1 h2).2.2, (F.hLC σ hσ i hi h1).2.2]
    rfl

/-- **One integer for the piece** (`CertificateRanges.hmod_of_pointwise` in the parameter). -/
theorem piece_mod : ∃ n : ℤ, ∀ σ ∈ F.I, ∑ i ∈ Finset.range F.N, F.code σ i
    = ∑ i ∈ Finset.range F.N, F.lean σ i + n * (2 * π) :=
  CertificateRanges.hmod_of_pointwise (E := ℝ) F.hI F.hIne F.continuousOn_diff F.pointwise

end BranchFamily

/-- **`hmod` of `chain_range`, in exactly the form it takes.** For a chain `k = 0, …, K` with
pieces `P k = φ k '' I_k` (the images of the parameter intervals under the Krawczyk solution maps,
as in `RotationContinuityChain.chain_pieces`), the code's angle `c k` and the Lean segment sum
`S k` of the orbit `φ k σ` are the sums of the family `F k` at `σ` (`hc`, `hS`: the meaning of
`c` and `S`). -/
theorem chain_hmod {E : Type*} (K : ℕ) (P : ℕ → Set E) (c S : ℕ → E → ℝ) (F : ℕ → BranchFamily)
    (φ : ℕ → ℝ → E) (hP : ∀ k ≤ K, P k = φ k '' (F k).I)
    (hc : ∀ k ≤ K, ∀ σ ∈ (F k).I, c k (φ k σ) = ∑ i ∈ Finset.range (F k).N, (F k).code σ i)
    (hS : ∀ k ≤ K, ∀ σ ∈ (F k).I, S k (φ k σ) = ∑ i ∈ Finset.range (F k).N, (F k).lean σ i) :
    ∀ k ≤ K, ∃ n : ℤ, ∀ x ∈ P k, c k x = S k x + n * (2 * π) := by
  intro k hk
  obtain ⟨n, hn⟩ := (F k).piece_mod
  refine ⟨n, fun x hx => ?_⟩
  rw [hP k hk] at hx
  obtain ⟨σ, hσ, rfl⟩ := hx
  rw [hc k hk σ hσ, hS k hk σ hσ]
  exact hn σ hσ

/-! ### The Lean increment of a Levi-Civita piece is the regularized-time integral -/

/-- **`lc_segment'` with the angle.** The solution piece `γ` of `fieldVec` built from a
regularized segment (as in `ChartIdentities.lc_segment'`: same hypotheses, same conclusions) also
satisfies `∫_0^d γ t 3 dt = ∫_{s₀}^{s₁} leanIntegrand pair23 (y s) ds`: the Lean increment
`lean i = ∫_0^{d i} γ i t 3` of a regular segment is the field `hLC` of `orbit_mod`. -/
theorem lc_segment_angle {y : ℝ → Fin 6 → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hc : Convex ℝ J)
    {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) (hsub : Icc s₀ s₁ ⊆ J)
    (hy : ∀ s ∈ J, HasDerivAt y (fieldLC (y s)) s) (hG0 : GLC (y s₀) = 0)
    (hxi : ∀ s ∈ J, xi (y s) ≠ 0) (hE : ∀ s ∈ J, E1 pair23 (y s) ≠ 0)
    (hLp : ∀ s ∈ J, Lp (y s) ≠ 0) (hLm : ∀ s ∈ J, Lm (y s) ≠ 0) :
    ∃ γ : ℝ → Fin 6 → ℝ, 0 ≤ ∫ σ in s₀..s₁, thetaLC (y σ) ∧
      Glue.SolOn fieldVec γ (Icc 0 (∫ σ in s₀..s₁, thetaLC (y σ))) ∧
      γ 0 = fromLC pair23 (y s₀) ∧ γ (∫ σ in s₀..s₁, thetaLC (y σ)) = fromLC pair23 (y s₁) ∧
      (∀ t ∈ Icc 0 (∫ σ in s₀..s₁, thetaLC (y σ)), (State.ofVec (γ t)).Regular) ∧
      ∫ t in (0 : ℝ)..(∫ σ in s₀..s₁, thetaLC (y σ)), γ t 3
        = ∫ s in s₀..s₁, leanIntegrand pair23 (y s) := by
  have hs₀ : s₀ ∈ J := hsub (left_mem_Icc.mpr hs)
  have hs₁ : s₁ ∈ J := hsub (right_mem_Icc.mpr hs)
  -- `G_R` vanishes on all of `J` (as in `CertificateChart.lc_segment`)
  have hGd : ∀ s ∈ J, HasDerivAt (fun s => GLC (y s)) 0 s := fun s hs' =>
    firstIntegralGLC y s (hy s hs') (hLp s hs') (hLm s hs')
  have hGJ : ∀ s ∈ J, GLC (y s) = 0 := by
    intro s hs'
    have key : ∀ a b, a ∈ J → b ∈ J → a ≤ b → GLC (y b) = GLC (y a) := by
      intro a b ha hb hab
      have hsubab : Icc a b ⊆ J := hc.ordConnected.out ha hb
      exact constant_of_has_deriv_right_zero (f := fun s => GLC (y s))
        (fun u hu => (hGd u (hsubab hu)).continuousAt.continuousWithinAt)
        (fun u hu => (hGd u (hsubab (Ico_subset_Icc_self hu))).hasDerivWithinAt) b
        (right_mem_Icc.mpr hab)
    rcases le_total s₀ s with h | h
    · rw [key s₀ s hs₀ hs' h, hG0]
    · rw [← key s s₀ hs' hs₀ h, hG0]
  have hyc : ContinuousOn y J := fun s hs' => (hy s hs').continuousAt.continuousWithinAt
  have hθc : ContinuousOn (fun s => thetaLC (y s)) J := continuous_thetaLC.comp_continuousOn hyc
  have hθp : ∀ s ∈ J, 0 < thetaLC (y s) := fun s hs' => thetaLC_pos (hxi s hs')
  have hcurve : ∀ s ∈ J, HasDerivAt (fun s => fromLC pair23 (y s))
      (thetaLC (y s) • fieldVec (fromLC pair23 (y s))) s := fun s hs' =>
    chartIdentity_pair23 y s (hy s hs') (hGJ s hs') (hxi s hs') (hE s hs') (hLp s hs') (hLm s hs')
  -- the time change (as in `CertificateChart.segment_of_timeChange`)
  have hR : ContinuousOn (fun s => (thetaLC (y s))⁻¹) J := hθc.inv₀ fun s hs' => (hθp s hs').ne'
  have hpos : ∀ s ∈ J, 0 < (thetaLC (y s))⁻¹ := fun s hs' => inv_pos.mpr (hθp s hs')
  have hx : ∀ s ∈ J, HasDerivAt (fun s => fromLC pair23 (y s))
      (((thetaLC (y s))⁻¹)⁻¹ • fieldVec (fromLC pair23 (y s))) s := fun s hs' => by
    rw [inv_inv]; exact hcurve s hs'
  obtain ⟨τ, γ, hmono, hτ0, hτd, hγx, hγd⟩ :=
    exists_time_change (F := fieldVec) hJ hc hs₀ hR hpos hx
  have hτd' : ∀ s ∈ J, HasDerivAt τ (thetaLC (y s)) s := fun s hs' => by
    have h := hτd s hs'
    rw [inv_inv] at h
    exact h
  have huI : uIcc s₀ s₁ ⊆ J := by rw [uIcc_of_le hs]; exact hsub
  have hint : ∫ σ in s₀..s₁, thetaLC (y σ) = τ s₁ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs' => hτd' s (huI hs'))
      ((hθc.mono huI).intervalIntegrable), hτ0, sub_zero]
  rw [hint]
  have hτc : ContinuousOn τ (Icc s₀ s₁) := fun s hs' =>
    (hτd' s (hsub hs')).continuousAt.continuousWithinAt
  have hcover : ∀ t ∈ Icc 0 (τ s₁), ∃ s ∈ Icc s₀ s₁, τ s = t := by
    intro t ht
    rw [← hτ0] at ht
    obtain ⟨s, hs', hst⟩ := intermediate_value_Icc hs hτc ht
    exact ⟨s, hs', hst⟩
  refine ⟨γ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hτ0]
    exact hmono.monotoneOn hs₀ hs₁ hs
  · intro t ht
    obtain ⟨s, hs', rfl⟩ := hcover t ht
    exact (hγd s (hsub hs')).hasDerivWithinAt
  · rw [← hτ0]; exact hγx s₀ hs₀
  · exact hγx s₁ hs₁
  · intro t ht
    obtain ⟨s, hs', rfl⟩ := hcover t ht
    rw [hγx s (hsub hs')]
    exact regular_fromLC23 (hxi s (hsub hs')) (hE s (hsub hs')) (hLp s (hsub hs'))
  · -- change of variables `t = τ s`
    have hg : ContinuousOn (fun t => γ t 3) (τ '' uIcc s₀ s₁) := by
      rintro t ⟨s, hs', rfl⟩
      exact ((continuous_apply 3).continuousAt.comp
        (hγd s (huI hs')).continuousAt).continuousWithinAt
    have hcv := intervalIntegral.integral_comp_mul_deriv' (g := fun t => γ t 3)
      (fun s hs' => hτd' s (huI hs')) (hθc.mono huI) hg
    rw [hτ0] at hcv
    rw [← hcv]
    apply intervalIntegral.integral_congr
    intro s hs'
    simp only [Function.comp, leanIntegrand]
    rw [hγx s (huI hs'), mul_comm]

end CollinearScattering.BranchInteger
