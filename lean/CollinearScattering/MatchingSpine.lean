import CollinearScattering.MatchingStatements
import CollinearScattering.ShadowSpine

/-!
# The spine of Statement S (`FullImage.MatchingStatement`)

The assembly `matching_of` that derives `MatchingStatement` from the four self-contained
statements and the parametric scheme premise of `MatchingStatements.lean` (with
`ChainWindow.chainWindow`).

* `CoverStatement`: the six certified ranges and their negatives cover the circle with a
  uniform margin.
* `MirrorWindowStatement`: the window of `chainWindow` for the mirrored orbits (rotation `-Δ`).
* `SliceStatement`: at a regular member strictly inside the box, an affine two-parameter slice
  of stable coordinates along which the shape ratio of the outcome is the identity to first
  order (and the slice consists of admissible members).
* `ShadowStatementK` (in `ShadowSpine`): the uniform physical shadow. For a fixed beam, the beam orbit at the beam
  chart point of a zero of the matching scheme is a scattering orbit of the beam, its outcome is
  continuous in the chart point, and it is close, after a positive rescaling, to the outcome of
  the member with stable coordinate `sL s` and rotation within `δ` of `ι + σ Δ θ`.
* `ParamSchemeU`: `ParamSchemeStatement'` over every box, chart and window, with the winding
  times diverging uniformly on the window.

The assembly: a box with `ρL` small (so that the tail rotation is below `δ / 8`), the target's
chart offset, the window whose rotation covers the target angle with margin `δ`, the slice
ball of radius `r`, the scheme at one winding index, and the nine-coordinate box
(six scheme unknowns, two shape coordinates, one window parameter) of
`RegularPreimageBox.scatters_of_rotation_window`.
-/

open Set Filter Topology Metric

namespace CollinearScattering.MatchingSpine

open CollinearScattering CollinearScattering.Reduced CollinearScattering.ChainFamily
open CollinearScattering.ReducedShadow CollinearScattering.ParamSchemeSpec
open CollinearScattering.EjectionFamily CollinearScattering.FullImage
open CollinearScattering.OutcomeChart CollinearScattering.RegularPreimageBox
open CollinearScattering.CircleCover

/-! ## The nine-coordinate box -/

/-- Six scheme unknowns in `[-1, 1]`, two shape coordinates in the ball of radius `r`, and a
window parameter reparametrized by `φ`. If on the zeros with `|f θ| ≤ 1/2` the outcome is
physical, continuous, and its three coordinates are within `1/4` of `(z / r, f θ)`, every target
with coordinates `0` scatters. -/
theorem box9 {k : ℕ} {grav : ℝ} {m : Fin k → ℝ} {inc : Fin k → Pt} {Wset : Set (Fin k → Pt)}
    {F : (Fin 6 → ℝ) → (Fin 2 → ℝ) → ℝ → Fin 6 → ℝ}
    {O : (Fin 6 → ℝ) → (Fin 2 → ℝ) → ℝ → Fin k → Pt}
    {coord : (Fin k → Pt) → Fin 3 → ℝ} {f φ : ℝ → ℝ} {θ₀ θ₁ r : ℝ}
    (hθ : θ₀ < θ₁) (hr : 0 < r)
    (hF : ContinuousOn (fun w : (Fin 6 → ℝ) × (Fin 2 → ℝ) × ℝ => F w.1 w.2.1 w.2.2)
      (Icc (-1) 1 ×ˢ closedBall 0 r ×ˢ Icc θ₀ θ₁))
    (faces : ∀ X ∈ Icc (-1 : Fin 6 → ℝ) 1, ∀ z ∈ closedBall (0 : Fin 2 → ℝ) r,
      ∀ θ ∈ Icc θ₀ θ₁, ∀ i, (X i = -1 → F X z θ i ≤ 0) ∧ (X i = 1 → 0 ≤ F X z θ i))
    (hφ : ContinuousOn φ (Icc θ₀ θ₁)) (hφm : MapsTo φ (Icc θ₀ θ₁) (Icc θ₀ θ₁))
    (hf : ContinuousOn f (Icc θ₀ θ₁)) (hf0 : f (φ θ₀) ≤ -1) (hf1 : 1 ≤ f (φ θ₁))
    (sep : ∀ u ∈ Wset, ∀ w ∈ Wset, (∀ i, coord u i = coord w i) → u = w)
    (good : ∀ X ∈ Icc (-1 : Fin 6 → ℝ) 1, ∀ z ∈ closedBall (0 : Fin 2 → ℝ) r,
      ∀ θ ∈ Icc θ₀ θ₁, F X z θ = 0 → |f θ| ≤ 1 / 2 →
      O X z θ ∈ Wset ∧ Scatters grav m inc (O X z θ) ∧
      ContinuousWithinAt (fun w : (Fin 6 → ℝ) × (Fin 2 → ℝ) × ℝ => coord (O w.1 w.2.1 w.2.2))
        (Icc (-1) 1 ×ˢ closedBall 0 r ×ˢ Icc θ₀ θ₁) (X, z, θ) ∧
      |coord (O X z θ) 0 - z 0 / r| ≤ 1 / 4 ∧ |coord (O X z θ) 1 - z 1 / r| ≤ 1 / 4 ∧
      |coord (O X z θ) 2 - f θ| ≤ 1 / 4)
    {target : Fin k → Pt} (ht : target ∈ Wset) (h0 : ∀ i, coord target i = 0) :
    Scatters grav m inc target := by
  classical
  let S := Icc (-1 : Fin 6 → ℝ) 1 ×ˢ closedBall (0 : Fin 2 → ℝ) r ×ˢ Icc θ₀ θ₁
  let a : Fin 9 → ℝ := fun i => if i = 8 then θ₀ else -1
  let b : Fin 9 → ℝ := fun i => if i = 8 then θ₁ else 1
  let X : (Fin 9 → ℝ) → Fin 6 → ℝ := fun x j => x (Fin.castLE (by norm_num) j)
  let Z : (Fin 9 → ℝ) → Fin 2 → ℝ := fun x => ![r * x 6, r * x 7]
  let T : (Fin 9 → ℝ) → ℝ := fun x => φ (x 8)
  let M : (Fin 9 → ℝ) → (Fin 6 → ℝ) × (Fin 2 → ℝ) × ℝ := fun x => (X x, Z x, T x)
  let out : Fin 9 → Prop := fun i => 6 ≤ i.val
  let sel : (Fin 3 → ℝ) → Fin 9 → ℝ := fun h i =>
    if i = 6 then h 0 else if i = 7 then h 1 else if i = 8 then h 2 else 0
  let F9 : (Fin 9 → ℝ) → Fin 9 → ℝ := fun x i =>
    if h : i.val < 6 then F (X x) (Z x) (T x) ⟨i.val, h⟩ else 0
  let G : (Fin 9 → ℝ) → Fin 9 → ℝ := fun x => sel (coord (O (X x) (Z x) (T x)))
  let nom : (Fin 9 → ℝ) → Fin 9 → ℝ := fun x i => if i = 8 then f (φ (x 8)) else x i
  have ha8 : a 8 = θ₀ := by simp [a]
  have hb8 : b 8 = θ₁ := by simp [b]
  have hane : ∀ i, i ≠ 8 → a i = -1 := fun i h => by simp [a, h]
  have hbne : ∀ i, i ≠ 8 → b i = 1 := fun i h => by simp [b, h]
  have hab : ∀ i, a i < b i := fun i => by
    by_cases h : i = 8
    · rw [h, ha8, hb8]; exact hθ
    · rw [hane i h, hbne i h]; norm_num
  have hcast : ∀ j : Fin 6, (Fin.castLE (by norm_num) j : Fin 9) ≠ 8 := fun j h => by
    have := congrArg Fin.val h
    simp at this
    omega
  have h6 : (6 : Fin 9) ≠ 8 := by decide
  have h7 : (7 : Fin 9) ≠ 8 := by decide
  have hMmaps : MapsTo M (Icc a b) S := by
    intro x hx
    refine ⟨⟨fun j => ?_, fun j => ?_⟩, ?_, ?_⟩
    · have := hx.1 (Fin.castLE (by norm_num) j)
      rw [hane _ (hcast j)] at this
      simpa [X] using this
    · have := hx.2 (Fin.castLE (by norm_num) j)
      rw [hbne _ (hcast j)] at this
      simpa [X] using this
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr.le]
      have hx6 : |x 6| ≤ 1 := abs_le.2 ⟨by have := hx.1 6; rwa [hane 6 h6] at this,
        by have := hx.2 6; rwa [hbne 6 h6] at this⟩
      have hx7 : |x 7| ≤ 1 := abs_le.2 ⟨by have := hx.1 7; rwa [hane 7 h7] at this,
        by have := hx.2 7; rwa [hbne 7 h7] at this⟩
      intro j
      fin_cases j
      · show ‖r * x 6‖ ≤ r
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr]
        exact mul_le_of_le_one_right hr.le hx6
      · show ‖r * x 7‖ ≤ r
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr]
        exact mul_le_of_le_one_right hr.le hx7
    · exact hφm ⟨by have := hx.1 8; rwa [ha8] at this, by have := hx.2 8; rwa [hb8] at this⟩
  have hMcont : ContinuousOn M (Icc a b) := by
    have hX : Continuous X := continuous_pi fun j => continuous_apply _
    have hZ : Continuous Z := continuous_pi fun j => by
      fin_cases j
      · exact continuous_const.mul (continuous_apply 6)
      · exact continuous_const.mul (continuous_apply 7)
    have hT : ContinuousOn T (Icc a b) :=
      hφ.comp (continuous_apply 8).continuousOn fun x hx =>
        ⟨by have := hx.1 8; rwa [ha8] at this, by have := hx.2 8; rwa [hb8] at this⟩
    exact hX.continuousOn.prodMk (hZ.continuousOn.prodMk hT)
  have hF9 : ContinuousOn F9 (Icc a b) := by
    refine continuousOn_pi.2 fun i => ?_
    by_cases h : i.val < 6
    · have : (fun x => F9 x i) = fun x => F (X x) (Z x) (T x) ⟨i.val, h⟩ := by
        funext x; simp [F9, h]
      rw [this]
      exact (continuous_apply _).comp_continuousOn (hF.comp hMcont hMmaps)
    · have : (fun x => F9 x i) = fun _ => 0 := by funext x; simp [F9, h]
      rw [this]
      exact continuousOn_const
  have hXi : ∀ x (i : Fin 9) (h : i.val < 6), X x ⟨i.val, h⟩ = x i := fun x i h => rfl
  have low : ∀ x ∈ Icc a b, ∀ i, ¬out i → x i = a i → F9 x i ≤ 0 := by
    intro x hx i hi hxi
    have h : i.val < 6 := by simp only [out, not_le] at hi; exact hi
    have hi8 : i ≠ 8 := fun e => by rw [e] at h; simp at h
    have hm := hMmaps hx
    have := (faces (X x) hm.1 (Z x) hm.2.1 (T x) hm.2.2 ⟨i.val, h⟩).1
      (by rw [hXi, hxi, hane i hi8])
    simpa [F9, h] using this
  have high : ∀ x ∈ Icc a b, ∀ i, ¬out i → x i = b i → 0 ≤ F9 x i := by
    intro x hx i hi hxi
    have h : i.val < 6 := by simp only [out, not_le] at hi; exact hi
    have hi8 : i ≠ 8 := fun e => by rw [e] at h; simp at h
    have hm := hMmaps hx
    have := (faces (X x) hm.1 (Z x) hm.2.1 (T x) hm.2.2 ⟨i.val, h⟩).2
      (by rw [hXi, hxi, hbne i hi8])
    simpa [F9, h] using this
  have hfc : ContinuousOn (f ∘ φ) (Icc (a 8) (b 8)) := by
    rw [ha8, hb8]; exact hf.comp hφ hφm
  have hsel : Continuous sel := continuous_pi fun i => by
    simp only [sel]
    split_ifs
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 2
    · exact continuous_const
  -- on the matched set the six residuals vanish
  have hzero : ∀ x ∈ mset a b out F9, F (X x) (Z x) (T x) = 0 := by
    intro x hx
    funext j
    have h := hx.2 (Fin.castLE (by norm_num) j) (by simp [out])
    simpa [F9] using h
  have hfθ : ∀ x, (f ∘ φ) (x 8) ∈ Icc (-1 / 2 : ℝ) (1 / 2) → |f (T x)| ≤ 1 / 2 :=
    fun x hx => abs_le.2 ⟨by have := hx.1; norm_num at this ⊢; linarith, hx.2⟩
  have hG : ContinuousOn G (mset a b out F9 ∩ {x | (f ∘ φ) (x 8) ∈ Icc (-1 / 2) (1 / 2)}) := by
    intro x hx
    have hm := hMmaps hx.1.1
    obtain ⟨-, -, hcw, -⟩ := good (X x) hm.1 (Z x) hm.2.1 (T x) hm.2.2 (hzero x hx.1) (hfθ x hx.2)
    have hMw : ContinuousWithinAt M (mset a b out F9 ∩ {x | (f ∘ φ) (x 8) ∈ Icc (-1 / 2) (1 / 2)})
        x := (hMcont x hx.1.1).mono fun y hy => hy.1.1
    have h2 := ContinuousWithinAt.comp (f := M) (g := fun w => coord (O w.1 w.2.1 w.2.2)) hcw hMw
      (fun y hy => hMmaps hy.1.1)
    exact hsel.continuousAt.comp_continuousWithinAt h2
  have nomShape : ∀ x ∈ Icc a b, ∀ i, out i → i ≠ 8 → |nom x i - x i| ≤ 0 := by
    intro x _ i _ hi8
    simp [nom, hi8]
  have nomAngle : ∀ x ∈ Icc a b, |nom x 8 - (f ∘ φ) (x 8)| ≤ 0 := by
    intro x _
    simp [nom]
  have hout : ∀ i : Fin 9, out i → i = 6 ∨ i = 7 ∨ i = 8 := by
    intro i hi
    have hlt := i.isLt
    simp only [out] at hi
    have : i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by omega
    rcases this with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have err : ∀ x ∈ mset a b out F9, (f ∘ φ) (x 8) ∈ Icc (-1 / 2) (1 / 2) →
      ∀ i, out i → |G x i - nom x i| ≤ 1 / 4 := by
    intro x hx hxf i hi
    have hm := hMmaps hx.1
    obtain ⟨-, -, -, e0, e1, e2⟩ :=
      good (X x) hm.1 (Z x) hm.2.1 (T x) hm.2.2 (hzero x hx) (hfθ x hxf)
    have hz0 : Z x 0 / r = x 6 := by
      show r * x 6 / r = x 6
      field_simp
    have hz1 : Z x 1 / r = x 7 := by
      show r * x 7 / r = x 7
      field_simp
    rcases hout i hi with rfl | rfl | rfl
    · simpa [G, sel, nom, hz0] using e0
    · simpa [G, sel, nom, hz1] using e1
    · simpa [G, sel, nom, T] using e2
  have separates : ∀ u ∈ Wset, ∀ w ∈ Wset,
      (∀ i, out i → sel (coord u) i = sel (coord w) i) → u = w := by
    intro u hu w hw h
    refine sep u hu w hw fun j => ?_
    fin_cases j
    · simpa [sel] using h 6 (by simp [out])
    · simpa [sel] using h 7 (by simp [out])
    · simpa [sel] using h 8 (by simp [out])
  have physical : ∀ x ∈ mset a b out F9, (f ∘ φ) (x 8) ∈ Icc (-1 / 2) (1 / 2) →
      ∃ v ∈ Wset, Scatters grav m inc v ∧ ∀ i, out i → sel (coord v) i = G x i := by
    intro x hx hxf
    have hm := hMmaps hx.1
    obtain ⟨hW, hSc, -⟩ := good (X x) hm.1 (Z x) hm.2.1 (T x) hm.2.2 (hzero x hx) (hfθ x hxf)
    exact ⟨_, hW, hSc, fun i _ => rfl⟩
  have shapeIn : ∀ i, out i → i ≠ 8 →
      a i + (0 + 1 / 4) ≤ sel (coord target) i ∧ sel (coord target) i ≤ b i - (0 + 1 / 4) := by
    intro i hi hi8
    rcases hout i hi with rfl | rfl | rfl
    · simp only [sel, if_pos rfl, h0, hane 6 h6, hbne 6 h6]; norm_num
    · simp only [sel, show (7 : Fin 9) ≠ 6 by decide, if_false, h0, hane 7 h7,
        hbne 7 h7]; norm_num
    · exact absurd rfl hi8
  have angleIn : (-1 / 2 : ℝ) + (0 + 1 / 4) ≤ sel (coord target) 8 ∧
      sel (coord target) 8 ≤ 1 / 2 - (0 + 1 / 4) := by
    simp only [sel, show (8 : Fin 9) ≠ 6 by decide, show (8 : Fin 9) ≠ 7 by decide, if_false,
      h0]
    norm_num
  exact scatters_of_rotation_window hab out 8 (by simp [out]) hF9 low high hfc
    (by rw [ha8]; simp only [Function.comp]; linarith) (by norm_num)
    (by rw [hb8]; simp only [Function.comp]; linarith) hG nomShape nomAngle err
    (fun u => sel (coord u)) separates physical ht shapeIn angleIn

/-! ## Analytic estimates at the target -/

lemma rot_neg_rot (ψ : ℝ) (X : Pt) : rot ψ (rot (-ψ) X) = X := by
  apply toC_injective
  rw [LagrangeSide.toC_rot, LagrangeSide.toC_rot, ← mul_assoc, ← Complex.exp_add]
  rw [show (ψ : ℂ) * Complex.I + ((-ψ : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
    Complex.exp_zero, one_mul]

lemma z₁_smul (t : ℝ) (B : Fin 3 → Pt) : z₁ (t • B) = (t : ℂ) * z₁ B := by
  unfold z₁
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, toC_smul_real]

lemma z₂_smul (t : ℝ) (B : Fin 3 → Pt) : z₂ (t • B) = (t : ℂ) * z₂ B := by
  unfold z₂
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, toC_smul_real]

/-- The outcome of a matched orbit, rescaled by `lam` and rotated back, is near the target `b`:
its angle coordinate is `φ'` up to `δ / 16` and its shape ratio is within `r / 8` of that of
`w`. -/
lemma est {b w B : Fin 3 → Pt} {c δ r ρ₀ ε lam ψ φ' : ℝ}
    (hρ : ∀ u : Fin 3 → Pt, ‖u - b‖ ≤ ρ₀ →
      u 1 ≠ u 0 ∧ |Complex.arg (z₁ u * Complex.exp (-(c : ℂ) * Complex.I))| ≤ δ / 16)
    (hUC : ∀ u u' : Fin 3 → Pt, ‖u - b‖ ≤ ρ₀ → ‖u' - b‖ ≤ ρ₀ → ‖u - u'‖ ≤ ε →
      ‖ratio u - ratio u'‖ ≤ r / 8)
    (hw : ‖w - b‖ ≤ ρ₀ / 2) (hε : ε ≤ ρ₀ / 2) (hlam : 0 < lam)
    (hB : ‖lam • B - (fun i => rot ψ (w i))‖ ≤ ε)
    (hψ : Complex.exp (ψ * Complex.I) = Complex.exp (φ' * Complex.I)) (hφ' : |φ'| ≤ 1)
    (hδ1 : δ ≤ 1) :
    z₁ B * Complex.exp (-(c : ℂ) * Complex.I) ∈ Complex.slitPlane ∧
    |Complex.arg (z₁ B * Complex.exp (-(c : ℂ) * Complex.I)) - φ'| ≤ δ / 16 ∧
    ‖ratio B - ratio w‖ ≤ r / 8 := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → Pt, u = fun i => rot (-ψ) ((lam • B) i) := ⟨_, rfl⟩
  have hlB : lam • B = fun i => rot ψ (u i) := by
    funext i; rw [hu, rot_neg_rot]
  have huw : ‖u - w‖ ≤ ε := by
    refine (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) hB)).2 fun i => ?_
    have h1 : (u - w) i = rot (-ψ) ((lam • B - fun i => rot ψ (w i)) i) := by
      have := rot_neg_rot (-ψ) (w i)
      rw [neg_neg] at this
      simp only [Pi.sub_apply, hu]
      rw [rot_sub, this]
    rw [h1, norm_rot]
    exact (norm_le_pi_norm _ i).trans hB
  have hub : ‖u - b‖ ≤ ρ₀ := by
    have : ‖u - b‖ ≤ ‖u - w‖ + ‖w - b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  obtain ⟨hu10, harg⟩ := hρ u hub
  have hzl : z₁ (lam • B) = (lam : ℂ) * z₁ B := z₁_smul lam B
  have hzr : z₁ (lam • B) = Complex.exp (ψ * Complex.I) * z₁ u := by rw [hlB, z₁_rot]
  have hZu : z₁ u * Complex.exp (-(c : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (z₁_ne_zero hu10) (Complex.exp_ne_zero _)
  have hz1B : z₁ B = ((lam⁻¹ : ℝ) : ℂ) * (Complex.exp (ψ * Complex.I) * z₁ u) := by
    rw [← hzr, hzl, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hlam.ne',
      Complex.ofReal_one, one_mul]
  have hkey : z₁ B * Complex.exp (-(c : ℂ) * Complex.I) = ((lam⁻¹ : ℝ) : ℂ) *
      (Complex.exp (φ' * Complex.I) * (z₁ u * Complex.exp (-(c : ℂ) * Complex.I))) := by
    rw [hz1B, hψ]; ring
  have hpi := Real.pi_gt_three
  have hφa := abs_le.1 hφ'
  have harga := abs_le.1 harg
  have harge : Complex.arg (Complex.exp (φ' * Complex.I)) = φ' := by
    rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith
  have hsum : Complex.arg (Complex.exp (φ' * Complex.I)) +
      Complex.arg (z₁ u * Complex.exp (-(c : ℂ) * Complex.I)) ∈ Ioc (-Real.pi) Real.pi := by
    rw [harge]
    constructor <;> linarith
  have harg2 : Complex.arg (z₁ B * Complex.exp (-(c : ℂ) * Complex.I)) =
      φ' + Complex.arg (z₁ u * Complex.exp (-(c : ℂ) * Complex.I)) := by
    rw [hkey, Complex.arg_real_mul _ (inv_pos.2 hlam),
      Complex.arg_mul (Complex.exp_ne_zero _) hZu hsum, harge]
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.mem_slitPlane_iff_arg, harg2]
    refine ⟨fun h => by linarith, ?_⟩
    rw [hkey]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero hlam.ne'))
      (mul_ne_zero (Complex.exp_ne_zero _) hZu)
  · rw [harg2, add_sub_cancel_left]
    exact harg
  · have h1 : ratio (lam • B) = ratio B := by
      unfold ratio
      rw [hzl, z₂_smul]
      exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hlam.ne')
    have h2 : ratio (lam • B) = ratio u := by
      unfold ratio
      rw [hlB, z₁_rot, z₂_rot]
      exact mul_div_mul_left _ _ (Complex.exp_ne_zero _)
    rw [← h1, h2]
    exact hUC u w hub (by linarith [norm_nonneg (w - b)]) huw

/-! ## Window choice and orientation -/

lemma window_choice (hM : MirrorWindowStatement) {ℓL LL ρL : ℝ}
    {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} {ℓE LE ρE : ℝ}
    {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hB : ReducedShadow.Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE)
    (hdGL : EndRowsManifold.DGcubeL) (hdGE : EndRowsManifold.DGcubeE)
    (hch : ∀ c : Fin 6, FinalCertificate.ShootChain (chainLo c) (chainHi c))
    {δ x : ℝ} (c : Fin 6) (k : ℤ)
    (hc : (chainLo c + δ ≤ x + k * (2 * Real.pi) ∧ x + k * (2 * Real.pi) ≤ chainHi c - δ) ∨
      (chainLo c + δ ≤ -x + k * (2 * Real.pi) ∧ -x + k * (2 * Real.pi) ≤ chainHi c - δ)) :
    ∃ θ₀ θ₁, θ₀ < θ₁ ∧ ∃ (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL
      (ℓE := ℓE) (LE := LE) (ρE := ρE) ΨE) (m : ℤ),
      (W.Δ θ₀ ≤ x + m * (2 * Real.pi) - δ ∧ x + m * (2 * Real.pi) + δ ≤ W.Δ θ₁) ∨
      (W.Δ θ₁ ≤ x + m * (2 * Real.pi) - δ ∧ x + m * (2 * Real.pi) + δ ≤ W.Δ θ₀) := by
  rcases hc with hc | hc
  · obtain ⟨N, θ₀, θ₁, hθ, W, hW⟩ := ChainWindow.chainWindow ΦL ΨL ΦE ΨE (chainLo c)
      (chainHi c) hB hdGL hdGE (hch c).toFinalChain
    have e : ((k - N : ℤ) : ℝ) * (2 * Real.pi) = k * (2 * Real.pi) - N * (2 * Real.pi) := by
      push_cast; ring
    refine ⟨θ₀, θ₁, hθ, W, k - N, ?_⟩
    rw [e]
    rcases hW with h | h
    · exact Or.inl ⟨by linarith [h.1, hc.1], by linarith [h.2, hc.2]⟩
    · exact Or.inr ⟨by linarith [h.1, hc.1], by linarith [h.2, hc.2]⟩
  · obtain ⟨N, θ₀, θ₁, hθ, W, hW⟩ := hM ΦL ΨL ΦE ΨE (chainLo c) (chainHi c) hB hdGL hdGE
      (hch c).toFinalChain
    have e : ((-k - N : ℤ) : ℝ) * (2 * Real.pi) = -(k * (2 * Real.pi)) - N * (2 * Real.pi) := by
      push_cast; ring
    refine ⟨θ₀, θ₁, hθ, W, -k - N, ?_⟩
    rw [e]
    rcases hW with h | h
    · exact Or.inl ⟨by linarith [h.1, hc.2], by linarith [h.2, hc.1]⟩
    · exact Or.inr ⟨by linarith [h.1, hc.2], by linarith [h.2, hc.1]⟩

lemma orient {g : ℝ → ℝ} {θ₀ θ₁ : ℝ}
    (h : (g θ₀ ≤ -1 ∧ 1 ≤ g θ₁) ∨ (g θ₁ ≤ -1 ∧ 1 ≤ g θ₀)) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ MapsTo φ (Icc θ₀ θ₁) (Icc θ₀ θ₁) ∧
      g (φ θ₀) ≤ -1 ∧ 1 ≤ g (φ θ₁) := by
  rcases h with h | h
  · exact ⟨id, continuous_id, mapsTo_id _, h.1, h.2⟩
  · refine ⟨fun t => θ₀ + θ₁ - t, by fun_prop,
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_, ?_⟩
    · show g (θ₀ + θ₁ - θ₀) ≤ -1
      rw [show θ₀ + θ₁ - θ₀ = θ₁ by ring]; exact h.1
    · show 1 ≤ g (θ₀ + θ₁ - θ₁)
      rw [show θ₀ + θ₁ - θ₁ = θ₀ by ring]; exact h.2

/-! ## The coordinates at the target -/

/-- The three outcome coordinates: shape ratio relative to the target over `r`, chart angle
over `δ`. -/
noncomputable def coordOf (c r δ : ℝ) (b u : Fin 3 → Pt) : Fin 3 → ℝ :=
  ![(chart c u 0 - (ratio b).re) / r, (chart c u 1 - (ratio b).im) / r, chart c u 2 / δ]

lemma coordOf_zero (c r δ : ℝ) (b u : Fin 3 → Pt) :
    coordOf c r δ b u 0 = ((ratio u).re - (ratio b).re) / r := rfl

lemma coordOf_one (c r δ : ℝ) (b u : Fin 3 → Pt) :
    coordOf c r δ b u 1 = ((ratio u).im - (ratio b).im) / r := rfl

lemma coordOf_two (c r δ : ℝ) (b u : Fin 3 → Pt) :
    coordOf c r δ b u 2 = Complex.arg (z₁ u * Complex.exp (-(c : ℂ) * Complex.I)) / δ := rfl

lemma continuousAt_coordOf {c r δ : ℝ} {b u : Fin 3 → Pt} (hu : u 1 ≠ u 0)
    (hs : z₁ u * Complex.exp (-(c : ℂ) * Complex.I) ∈ Complex.slitPlane) :
    ContinuousAt (coordOf c r δ b) u := by
  have hLc : Continuous (fun h : Fin 3 → ℝ =>
      ![(h 0 - (ratio b).re) / r, (h 1 - (ratio b).im) / r, h 2 / δ]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · show Continuous fun h : Fin 3 → ℝ => (h 0 - (ratio b).re) / r
      fun_prop
    · show Continuous fun h : Fin 3 → ℝ => (h 1 - (ratio b).im) / r
      fun_prop
    · show Continuous fun h : Fin 3 → ℝ => h 2 / δ
      fun_prop
  exact hLc.continuousAt.comp (continuousAt_chart hu hs)

lemma coordOf_separates {c r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) {a b : Fin 3 → Pt}
    {u w : Fin 3 → Pt} (hu : u ∈ EnergySphere (fun _ => (1 : ℝ)) a)
    (hw : w ∈ EnergySphere (fun _ => (1 : ℝ)) a)
    (h : ∀ i, coordOf c r δ b u i = coordOf c r δ b w i) : u = w := by
  refine chart_separates_energySphere (fun _ => one_pos) c hu hw fun i => ?_
  have h0 := (div_left_inj' hr.ne').1 (h 0)
  have h1 := (div_left_inj' hr.ne').1 (h 1)
  have h2 := (div_left_inj' hδ.ne').1 (h 2)
  fin_cases i
  · show chart c u 0 = chart c w 0
    linarith
  · show chart c u 1 = chart c w 1
    linarith
  · exact h2

lemma mul_exp_neg_arg (Z : ℂ) :
    Z * Complex.exp (-((Complex.arg Z : ℝ) : ℂ) * Complex.I) = (‖Z‖ : ℂ) := by
  nth_rewrite 1 [← Complex.norm_mul_exp_arg_mul_I Z]
  rw [mul_assoc, ← Complex.exp_add,
    show (Complex.arg Z : ℂ) * Complex.I + -(Complex.arg Z : ℂ) * Complex.I = 0 by ring,
    Complex.exp_zero, mul_one]

/-- A ball around the target on which `z₁ ≠ 0` and the angle coordinate is below `δ / 16`. -/
lemma target_ball {b : Fin 3 → Pt} (hb10 : b 1 ≠ b 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ₀ > 0, ∀ u : Fin 3 → Pt, ‖u - b‖ ≤ ρ₀ → u 1 ≠ u 0 ∧
      |Complex.arg (z₁ u * Complex.exp (-((Complex.arg (z₁ b) : ℝ) : ℂ) * Complex.I))| ≤
        δ / 16 := by
  have hZb : z₁ b * Complex.exp (-((Complex.arg (z₁ b) : ℝ) : ℂ) * Complex.I) =
      (‖z₁ b‖ : ℂ) := mul_exp_neg_arg _
  have hslb : z₁ b * Complex.exp (-((Complex.arg (z₁ b) : ℝ) : ℂ) * Complex.I) ∈
      Complex.slitPlane := by
    rw [hZb]; exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 (z₁_ne_zero hb10))
  have hcb : ContinuousAt (chart (Complex.arg (z₁ b))) b := continuousAt_chart hb10 hslb
  have hca : ContinuousAt (fun u => chart (Complex.arg (z₁ b)) u 2) b :=
    (continuous_apply 2).continuousAt.comp hcb
  have hb2 : chart (Complex.arg (z₁ b)) b 2 = 0 := by
    show Complex.arg (z₁ b * Complex.exp (-((Complex.arg (z₁ b) : ℝ) : ℂ) * Complex.I)) = 0
    rw [hZb, Complex.arg_ofReal_of_nonneg (norm_nonneg _)]
  have hlim : Tendsto (fun u => chart (Complex.arg (z₁ b)) u 2) (𝓝 b) (𝓝 0) := by
    have := hca.tendsto
    rwa [hb2] at this
  have h2 : ∀ᶠ u in 𝓝 b, dist (chart (Complex.arg (z₁ b)) u 2) 0 < δ / 16 :=
    Metric.tendsto_nhds.1 hlim (δ / 16) (by positivity)
  have h1 : ∀ᶠ u in 𝓝 b, u 1 - u 0 ≠ 0 :=
    ((continuous_apply 1).sub (continuous_apply 0)).continuousAt.eventually_ne
      (sub_ne_zero.2 hb10)
  obtain ⟨ρ, hρ, Hρ⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨ρ / 2, half_pos hρ, fun u hu => ?_⟩
  have := Hρ (show dist u b < ρ by rw [dist_eq_norm]; linarith)
  refine ⟨sub_ne_zero.1 this.1, ?_⟩
  have h := this.2
  rw [Real.dist_0_eq_abs] at h
  exact h.le

lemma target_coord {b : Fin 3 → Pt} {r δ : ℝ} (i : Fin 3) :
    coordOf (Complex.arg (z₁ b)) r δ b b i = 0 := by
  have hZb : z₁ b * Complex.exp (-((Complex.arg (z₁ b) : ℝ) : ℂ) * Complex.I) =
      (‖z₁ b‖ : ℂ) := mul_exp_neg_arg _
  fin_cases i
  · show ((ratio b).re - (ratio b).re) / r = 0
    simp
  · show ((ratio b).im - (ratio b).im) / r = 0
    simp
  · show Complex.arg (z₁ b * Complex.exp (-((Complex.arg (z₁ b) : ℝ) : ℂ) * Complex.I)) / δ = 0
    rw [hZb, Complex.arg_ofReal_of_nonneg (norm_nonneg _), zero_div]

/-- **The estimates at one zero of the scheme.** -/
lemma good_point {b B w : Fin 3 → Pt} {c δ r ρ₀ ε lam χ χ₀ ι σ D x y : ℝ} {m : ℤ}
    {z : Fin 2 → ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 < r)
    (hρ : ∀ u : Fin 3 → Pt, ‖u - b‖ ≤ ρ₀ →
      u 1 ≠ u 0 ∧ |Complex.arg (z₁ u * Complex.exp (-(c : ℂ) * Complex.I))| ≤ δ / 16)
    (hUC : ∀ u u' : Fin 3 → Pt, ‖u - b‖ ≤ ρ₀ → ‖u' - b‖ ≤ ρ₀ → ‖u - u'‖ ≤ ε →
      ‖ratio u - ratio u'‖ ≤ r / 8)
    (hw : ‖w - b‖ ≤ ρ₀ / 2) (hε : ε ≤ ρ₀ / 2) (hlam : 0 < lam)
    (hclose : ‖lam • B - (fun i => rot (χ - χ₀) (w i))‖ ≤ ε)
    (hχ : |χ - (ι + σ * D)| ≤ δ / 8) (hσ : σ = 1 ∨ σ = -1) (hx : x = σ * (χ₀ - ι))
    (hy : y = x + m * (2 * Real.pi)) (hfθ : |σ * (D - y) / δ| ≤ 1 / 2)
    (hratz : ‖ratio w - ratio b - ⟨z 0, z 1⟩‖ ≤ min (1 / 8) (ρ₀ / 2) * ‖z‖) (hz : ‖z‖ ≤ r) :
    z₁ B * Complex.exp (-(c : ℂ) * Complex.I) ∈ Complex.slitPlane ∧
    |coordOf c r δ b B 0 - z 0 / r| ≤ 1 / 4 ∧ |coordOf c r δ b B 1 - z 1 / r| ≤ 1 / 4 ∧
    |coordOf c r δ b B 2 - σ * (D - y) / δ| ≤ 1 / 4 := by
  have hfa : |σ * (D - y)| ≤ δ / 2 := by
    rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ] at hfθ
    linarith
  have hφ'1 : |σ * (D - y) + (χ - (ι + σ * D))| ≤ 1 := by
    have := abs_add_le (σ * (D - y)) (χ - (ι + σ * D))
    linarith
  have hexp : Complex.exp (((χ - χ₀ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((σ * (D - y) + (χ - (ι + σ * D)) : ℝ) : ℂ) * Complex.I) := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, χ - χ₀ = σ * (D - y) + (χ - (ι + σ * D)) + k * (2 * Real.pi) := by
      rcases hσ with h | h
      · exact ⟨m, by rw [hy, hx, h]; ring⟩
      · exact ⟨-m, by rw [hy, hx, h]; push_cast; ring⟩
    rw [hk]
    push_cast
    rw [add_mul, Complex.exp_add,
      show (k : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I = k * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨hslit, harg, hrat⟩ := est hρ hUC hw hε hlam hclose hexp hφ'1 hδ1
  have htot : ‖ratio B - ratio b - ⟨z 0, z 1⟩‖ ≤ r / 4 := by
    have h1 : ratio B - ratio b - ⟨z 0, z 1⟩ =
        (ratio B - ratio w) + (ratio w - ratio b - ⟨z 0, z 1⟩) := by ring
    have h2 : min (1 / 8) (ρ₀ / 2) * ‖z‖ ≤ r / 8 := by
      have := min_le_left (1 / 8 : ℝ) (ρ₀ / 2)
      nlinarith [norm_nonneg z]
    rw [h1]
    linarith [norm_add_le (ratio B - ratio w) (ratio w - ratio b - ⟨z 0, z 1⟩)]
  refine ⟨hslit, ?_, ?_, ?_⟩
  · have hre := Complex.abs_re_le_norm (ratio B - ratio b - ⟨z 0, z 1⟩)
    have : coordOf c r δ b B 0 - z 0 / r = (ratio B - ratio b - ⟨z 0, z 1⟩).re / r := by
      rw [coordOf_zero, Complex.sub_re, Complex.sub_re]
      ring
    rw [this, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    linarith
  · have him := Complex.abs_im_le_norm (ratio B - ratio b - ⟨z 0, z 1⟩)
    have : coordOf c r δ b B 1 - z 1 / r = (ratio B - ratio b - ⟨z 0, z 1⟩).im / r := by
      rw [coordOf_one, Complex.sub_im, Complex.sub_im]
      ring
    rw [this, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    linarith
  · have : coordOf c r δ b B 2 - σ * (D - y) / δ =
        (Complex.arg (z₁ B * Complex.exp (-(c : ℂ) * Complex.I)) - σ * (D - y)) / δ := by
      rw [coordOf_two]
      ring
    rw [this, abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
    have := abs_sub_le (Complex.arg (z₁ B * Complex.exp (-(c : ℂ) * Complex.I)))
      (σ * (D - y) + (χ - (ι + σ * D))) (σ * (D - y))
    have h3 : |σ * (D - y) + (χ - (ι + σ * D)) - σ * (D - y)| ≤ δ / 8 := by
      rw [add_sub_cancel_left]; exact hχ
    linarith

/-! ## The assembly -/

/-- **Statement S from S1 to S4 and the scheme.** -/
theorem matching_of (hC : CoverStatement) (hM : MirrorWindowStatement) (hSl : SliceStatement)
    (hSh : ShadowStatementK) (hP : ParamSchemeU) : MatchingStatement := by
  intro hdGL hdGE hch
  obtain ⟨δc, hδc, Hcov⟩ := hC
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min δc 1 := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ lt_min hδc one_pos
  have hδ1 : δ ≤ 1 := hδdef ▸ min_le_right _ _
  have hδδ : δ ≤ δc := hδdef ▸ min_le_left _ _
  obtain ⟨ℓL, LL, ℓE, LE, hLK, ρ₁, hρ₁, HB⟩ := AccumulationFinal.exists_boxes_small
  obtain ⟨ρ₂, hρ₂, Hsh⟩ := hSh (δ / 8) (by positivity) ℓL ℓE
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  obtain ⟨ΦL, ΨL, ΦE, ΨE, hB⟩ := HB (min ρ₁ ρ₂) (min ρ₁ ρ₂) hρ (min_le_left _ _) hρ
    (min_le_left _ _)
  refine ⟨ℓL, LL, min ρ₁ ρ₂, ΦL, ΨL, hB.hBL, ?_⟩
  intro e v he hv hsum hmid s₀ χ₀ q p hmem hstrict hreg hsph
  obtain ⟨K, ι, σ, Bout, hσ, Hwin⟩ := Hsh hB hLK (min_le_right _ _) e v he hv hsum hmid
  -- the target and its chart offset
  obtain ⟨b, hbdef⟩ : ∃ b, b = Out ΨL s₀ χ₀ := ⟨_, rfl⟩
  rw [← hbdef] at hsph ⊢
  have hb10 : b 1 ≠ b 0 := hsph.2.2 1 0 (by decide)
  obtain ⟨ρ₀, hρ₀, Hρ₀⟩ := target_ball hb10 hδ
  -- the window
  obtain ⟨x, hx⟩ : ∃ x, x = σ * (χ₀ - ι) := ⟨_, rfl⟩
  obtain ⟨cc, k, hck⟩ := Hcov x
  have hck' : (chainLo cc + δ ≤ x + k * (2 * Real.pi) ∧
      x + k * (2 * Real.pi) ≤ chainHi cc - δ) ∨
      (chainLo cc + δ ≤ -x + k * (2 * Real.pi) ∧ -x + k * (2 * Real.pi) ≤ chainHi cc - δ) := by
    rcases hck with h | h
    · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨θ₀, θ₁, hθ, W, m, hW⟩ := window_choice hM hB hdGL hdGE hch cc k hck'
  obtain ⟨y, hy⟩ : ∃ y, y = x + m * (2 * Real.pi) := ⟨_, rfl⟩
  rw [← hy] at hW
  -- the slice
  obtain ⟨Ls, hLs, HLs⟩ := hSl hB.hBL s₀ χ₀ q p hmem hstrict hreg
  obtain ⟨r, hr, Hr⟩ := HLs (min (1 / 8) (ρ₀ / 2)) (by positivity)
  rw [← hbdef] at Hr
  -- uniform continuity of the shape ratio near the target
  have hz1 : Continuous z₁ := toCL.continuous.comp ((continuous_apply 1).sub (continuous_apply 0))
  have hz2 : Continuous z₂ := toCL.continuous.comp ((continuous_apply 2).sub (continuous_apply 0))
  have hcont : ContinuousOn ratio (closedBall b ρ₀) := fun u hu =>
    (hz2.continuousAt.div hz1.continuousAt
      (z₁_ne_zero (Hρ₀ u (by rwa [mem_closedBall, dist_eq_norm] at hu)).1)).continuousWithinAt
  obtain ⟨εu, hεu, Hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall b ρ₀).uniformContinuousOn_of_continuous hcont) (r / 8) (by positivity)
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = min (εu / 2) (ρ₀ / 2) := ⟨_, rfl⟩
  have hε : 0 < ε := hεdef ▸ lt_min (half_pos hεu) (half_pos hρ₀)
  have hεu' : ε < εu := hεdef ▸ (min_le_left _ _).trans_lt (half_lt_self hεu)
  have hερ : ε ≤ ρ₀ / 2 := hεdef ▸ min_le_right _ _
  have hUC : ∀ u u' : Fin 3 → Pt, ‖u - b‖ ≤ ρ₀ → ‖u' - b‖ ≤ ρ₀ → ‖u - u'‖ ≤ ε →
      ‖ratio u - ratio u'‖ ≤ r / 8 := by
    intro u u' hu hu' huu
    have := Hu u (by rwa [mem_closedBall, dist_eq_norm]) u' (by rwa [mem_closedBall, dist_eq_norm])
      (by rw [dist_eq_norm]; linarith)
    rw [dist_eq_norm] at this
    exact this.le
  -- the scheme on the slice ball
  have hSr : ∀ z ∈ closedBall (0 : Fin 2 → ℝ) r, ‖z‖ ≤ r := fun z hz =>
    mem_closedBall_zero_iff.1 hz
  obtain ⟨μmax, T₀, S₀, Wc, Cq, rr, tn, hT₀, hS₀, hCq, hrr, hrrc, -, hdiv, Hsch⟩ :=
    hP hB K W (closedBall (0 : Fin 2 → ℝ) r) Ls (isCompact_closedBall _ _) hLs.continuousOn
      fun z hz => (Hr z (hSr z hz)).1
  obtain ⟨ξ₁, μ₁, M, hξ₁, hμ₁, Hzero⟩ := Hwin W (closedBall (0 : Fin 2 → ℝ) r) Ls
    (isCompact_closedBall _ _) hLs.continuousOn
    (fun z hz => ⟨(Hr z (hSr z hz)).1, χ₀, (Hr z (hSr z hz)).2.1⟩)
    μmax T₀ S₀ Wc Cq rr hT₀ hS₀ hCq hrr hrrc ε hε
  obtain ⟨N, HN⟩ := Hsch ξ₁ μ₁ hξ₁ hμ₁
  obtain ⟨n₀, hn₀⟩ := hdiv M
  obtain ⟨ctrl, F, hctrl, hF, hfaces, hzeros⟩ := HN (max N n₀) (le_max_left _ _)
  -- the normalized angle along the window, and its orientation
  have hfcont : ContinuousOn (fun θ => σ * (W.Δ θ - y) / δ) (Icc θ₀ θ₁) :=
    (continuousOn_const.mul (W.Δ_cont.sub continuousOn_const)).div_const δ
  have hle : ∀ t : ℝ, t ≤ -δ → t / δ ≤ -1 := fun t ht => by rw [div_le_iff₀ hδ]; linarith
  have hge : ∀ t : ℝ, δ ≤ t → 1 ≤ t / δ := fun t ht => by rw [le_div_iff₀ hδ]; linarith
  have hfo : (σ * (W.Δ θ₀ - y) / δ ≤ -1 ∧ 1 ≤ σ * (W.Δ θ₁ - y) / δ) ∨
      (σ * (W.Δ θ₁ - y) / δ ≤ -1 ∧ 1 ≤ σ * (W.Δ θ₀ - y) / δ) := by
    rcases hσ with h | h <;> rw [h] <;> rcases hW with h | h
    · exact Or.inl ⟨hle _ (by linarith [h.1]), hge _ (by linarith [h.2])⟩
    · exact Or.inr ⟨hle _ (by linarith [h.1]), hge _ (by linarith [h.2])⟩
    · exact Or.inr ⟨hle _ (by linarith [h.2]), hge _ (by linarith [h.1])⟩
    · exact Or.inl ⟨hle _ (by linarith [h.2]), hge _ (by linarith [h.1])⟩
  obtain ⟨φ, hφc, hφm, hf0, hf1⟩ := orient (g := fun θ => σ * (W.Δ θ - y) / δ) hfo
  refine box9 (F := F) (O := fun X z θ => Bout (ctrl X z θ 0) (ctrl X z θ 1) (ctrl X z θ 2))
    (coord := coordOf (Complex.arg (z₁ b)) r δ b) (f := fun θ => σ * (W.Δ θ - y) / δ)
    hθ hr hF hfaces hφc.continuousOn hφm hfcont hf0 hf1
    (fun u hu w hw h => coordOf_separates hr hδ hu hw h) ?_ hsph target_coord
  -- the estimates at a zero
  intro X hX z hz θ hθ' hF0 hfθ
  have hz' : ‖z‖ ≤ r := hSr z hz
  obtain ⟨-, ⟨q', p', hmem'⟩, hOutz, hratz⟩ := Hr z hz'
  have hSZ := hzeros X hX z hz θ hθ' hF0
  have htn : M ≤ tn θ (max N n₀) := hn₀ _ (le_max_right _ _) θ hθ'
  have hZ := Hzero z hz θ hθ' (tn θ (max N n₀)) (ctrl X z θ) htn hSZ
  obtain ⟨hsphB, hscB, hcontB, lam, hlam, χ, hχ, hclose⟩ := hZ
  have hOutrot : Out ΨL (Ls z) χ = fun i => rot (χ - χ₀) (Out ΨL (Ls z) χ₀ i) := by
    have := Out_rotate hmem' (χ - χ₀)
    rwa [add_sub_cancel] at this
  rw [hOutrot] at hclose
  have hw : ‖Out ΨL (Ls z) χ₀ - b‖ ≤ ρ₀ / 2 := hOutz.trans (min_le_right _ _)
  have hfθ' : |σ * (W.Δ θ - y) / δ| ≤ 1 / 2 := hfθ
  obtain ⟨hslit, e0, e1, e2⟩ := good_point (b := b)
    (B := Bout (ctrl X z θ 0) (ctrl X z θ 1) (ctrl X z θ 2))
    (w := Out ΨL (Ls z) χ₀) (c := Complex.arg (z₁ b)) (δ := δ) (r := r) (ρ₀ := ρ₀) (ε := ε)
    (lam := lam) (χ := χ) (χ₀ := χ₀) (ι := ι) (σ := σ) (D := W.Δ θ) (x := x) (y := y) (m := m)
    (z := z) hδ hδ1 hr Hρ₀ hUC hw hερ hlam hclose hχ hσ hx hy hfθ' hratz hz'
  have hB10 := hsphB.2.2 1 0 (by decide)
  refine ⟨hsphB, hscB, ?_, e0, e1, e2⟩
  have hinner : ContinuousWithinAt
      (fun w : (Fin 6 → ℝ) × (Fin 2 → ℝ) × ℝ =>
        (ctrl w.1 w.2.1 w.2.2 0, ctrl w.1 w.2.1 w.2.2 1, ctrl w.1 w.2.1 w.2.2 2))
      (Icc (-1) 1 ×ˢ closedBall 0 r ×ˢ Icc θ₀ θ₁) (X, z, θ) := by
    have hc' := hctrl (X, z, θ) ⟨hX, hz, hθ'⟩
    exact ((continuous_apply 0).continuousAt.comp_continuousWithinAt hc').prodMk
      (((continuous_apply 1).continuousAt.comp_continuousWithinAt hc').prodMk
        ((continuous_apply 2).continuousAt.comp_continuousWithinAt hc'))
  have hO := ContinuousAt.comp_continuousWithinAt
    (g := fun y : ℝ × ℝ × ℝ => Bout y.1 y.2.1 y.2.2)
    (f := fun w : (Fin 6 → ℝ) × (Fin 2 → ℝ) × ℝ =>
      (ctrl w.1 w.2.1 w.2.2 0, ctrl w.1 w.2.1 w.2.2 1, ctrl w.1 w.2.1 w.2.2 2)) hcontB hinner
  exact ContinuousAt.comp_continuousWithinAt (g := coordOf (Complex.arg (z₁ b)) r δ b)
    (continuousAt_coordOf hB10 hslit) hO

end CollinearScattering.MatchingSpine
