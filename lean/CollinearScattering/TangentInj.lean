/-
The derivative of the entrance state `Xst ΨL s χ` (strictly inside the box) is transverse to
the time direction where the third coordinate `a` of the box point is nonzero: if `dX v = c • nfield (Xst ΨL s₀ χ₀)` then `v = 0`.

* The first Jacobi vector of `Xst ΨL s χ` is `exp (i χ)`, and that of its velocities is
  `β₁ exp (i χ) / R`; comparing the two sides gives `c a = 0`, so `c = 0` and `v.2 = 0`.
* The reduced vector is a differentiable function `Φ` of the state near `Xst`, with
  `Φ (Xst ΨL s χ) = revLin (boxPt ΨL s)`; the derivative of `boxPt` is injective.
-/
import CollinearScattering.CollisionFamily
import CollinearScattering.GraphC1

open Filter Topology Set

namespace CollinearScattering.TangentInj

open Reduced GlobalGluing LagrangeEjection EjectionFamily FullImage FlowDeriv NewtonFlow
  OutgoingC1 CollisionFamily

noncomputable section

section Diff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

lemma dinertia {f g : E → ℂ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun x => inertia (f x) (g x)) x := by
  unfold inertia
  simp only [Complex.normSq_apply]
  have r1 : DifferentiableAt ℝ (fun x => (f x).re) x := Complex.reCLM.differentiableAt.comp x hf
  have i1 : DifferentiableAt ℝ (fun x => (f x).im) x := Complex.imCLM.differentiableAt.comp x hf
  have r2 : DifferentiableAt ℝ (fun x => (g x).re) x := Complex.reCLM.differentiableAt.comp x hg
  have i2 : DifferentiableAt ℝ (fun x => (g x).im) x := Complex.imCLM.differentiableAt.comp x hg
  exact ((r1.mul r1).add (i1.mul i1)).add ((r2.mul r2).add (i2.mul i2))

lemma dbigR {f g : E → ℂ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h0 : f x ≠ 0) : DifferentiableAt ℝ (fun x => bigR (f x) (g x)) x := by
  have hI := dinertia hf hg
  have hpos := inertia_pos (g x) h0
  have hs : DifferentiableAt ℝ (fun x => size (f x) (g x)) x := hI.sqrt hpos.ne'
  have hspos := size_pos (g x) h0
  exact hs.mul (hs.sqrt hspos.ne')

end Diff

variable {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}

/-- The derivative of the box point. -/
def dbox (ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) (s₀ : LagrangeFrame.E3) :
    LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ) :=
  (LagrangeFrame.frame.symm : LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ)).comp
    ((fderiv ℝ ΨL s₀).prod (ContinuousLinearMap.id ℝ _))

lemma hasFDerivAt_boxPt (hBL : LBox ℓL LL ρL ΦL ΨL) {s₀ : LagrangeFrame.E3}
    (hs₀ : ‖s₀‖ + ℓL * ρL / LagrangeFrame.bL < ρL) :
    HasFDerivAt (boxPt ΨL) (dbox ΨL s₀) s₀ := by
  have hΨ := ((GraphC1.box_stable_contDiffOn hBL).1 s₀ hs₀).1.hasFDerivAt
  have h2 := hΨ.prodMk (hasFDerivAt_id s₀)
  have h3 := (LagrangeFrame.frame.symm :
    LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ)).hasFDerivAt.comp s₀ h2
  have e : boxPt ΨL = fun s => Lminus.toVec + (LagrangeFrame.frame.symm :
      LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ)) (ΨL s, s) := by
    funext s; rfl
  rw [e]
  exact h3.const_add _

lemma dbox_inj {s₀ : LagrangeFrame.E3} {x : LagrangeFrame.E3} (h : dbox ΨL s₀ x = 0) : x = 0 := by
  have h1 : LagrangeFrame.frame.symm ((fderiv ℝ ΨL s₀) x, x) = 0 := h
  have h2 : ((fderiv ℝ ΨL s₀) x, x) = 0 :=
    LagrangeFrame.frame.symm.injective (by rw [h1, map_zero])
  exact (Prod.ext_iff.1 h2).2

/-- The reduced vector of the box point as a continuous linear map. -/
def revCL : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := LinearMap.toContinuousLinearMap revLin

lemma revCL_apply (w : Fin 6 → ℝ) : revCL w = revLin w := rfl

/-! ## Linear functionals on states -/

/-- Evaluation at a body. -/
def pr (i : Fin 3) : Cfg →L[ℝ] Pt := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Pt) i

/-- The two Jacobi vectors of a configuration. -/
def jz1 : Cfg →L[ℝ] ℂ := b0 • (toCL.comp (pr 2) - toCL.comp (pr 0))
def jz2 : Cfg →L[ℝ] ℂ := a0 • toCL.comp (pr 1)

/-- The Jacobi vectors of the positions and of the velocities of a state. -/
def L1 : (Cfg × Cfg) →L[ℝ] ℂ := jz1.comp (ContinuousLinearMap.fst ℝ Cfg Cfg)
def L2 : (Cfg × Cfg) →L[ℝ] ℂ := jz2.comp (ContinuousLinearMap.fst ℝ Cfg Cfg)
def L3 : (Cfg × Cfg) →L[ℝ] ℂ := jz1.comp (ContinuousLinearMap.snd ℝ Cfg Cfg)
def L4 : (Cfg × Cfg) →L[ℝ] ℂ := jz2.comp (ContinuousLinearMap.snd ℝ Cfg Cfg)

lemma L1_apply (X : (Cfg × Cfg)) : L1 X = (b0 : ℂ) * (toC (X.1 2) - toC (X.1 0)) := by
  show (b0 : ℝ) • (toC (X.1 2) - toC (X.1 0)) = _
  rw [Complex.real_smul]

lemma L2_apply (X : (Cfg × Cfg)) : L2 X = (a0 : ℂ) * toC (X.1 1) := by
  show (a0 : ℝ) • toC (X.1 1) = _
  rw [Complex.real_smul]

lemma L3_apply (X : (Cfg × Cfg)) : L3 X = (b0 : ℂ) * (toC (X.2 2) - toC (X.2 0)) := by
  show (b0 : ℝ) • (toC (X.2 2) - toC (X.2 0)) = _
  rw [Complex.real_smul]

lemma L4_apply (X : (Cfg × Cfg)) : L4 X = (a0 : ℂ) * toC (X.2 1) := by
  show (a0 : ℝ) • toC (X.2 1) = _
  rw [Complex.real_smul]

/-- The reduced coordinates of a state. -/
def Q1 (X : (Cfg × Cfg)) : ℂ := L2 X / L1 X
def Q2 (X : (Cfg × Cfg)) : ℂ := (bigR (L1 X) (L2 X) : ℂ) * L3 X / L1 X
def Q3 (X : (Cfg × Cfg)) : ℂ := (bigR (L1 X) (L2 X) : ℂ) * L4 X / L1 X

/-- The reduced vector of a state. -/
def Φ (X : (Cfg × Cfg)) : Fin 6 → ℝ :=
  ![(Q1 X).re, (Q1 X).im, (Q2 X).re, (Q2 X).im, (Q3 X).re, (Q3 X).im]

lemma L_recon (w : Fin 6 → ℝ) (z : ℂ) :
    L1 (reconQ w z, reconP w z) = z ∧ L2 (reconQ w z, reconP w z) = (State.ofVec w).ζ * z ∧
      L3 (reconQ w z, reconP w z) =
        (State.ofVec w).β₁ * z / ((bigR z ((State.ofVec w).ζ * z) : ℝ) : ℂ) ∧
      L4 (reconQ w z, reconP w z) =
        (State.ofVec w).β₂ * z / ((bigR z ((State.ofVec w).ζ * z) : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [L1_apply]; exact bodies_Z₁ _ _
  · rw [L2_apply]; exact bodies_Z₂ _ _
  · rw [L3_apply]; exact bodies_Z₁ _ _
  · rw [L4_apply]; exact bodies_Z₂ _ _

lemma Φ_recon (w : Fin 6 → ℝ) {z : ℂ} (hz : z ≠ 0) : Φ (reconQ w z, reconP w z) = w := by
  obtain ⟨h1, h2, h3, h4⟩ := L_recon w z
  have hR : ((bigR z ((State.ofVec w).ζ * z) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (bigR_pos _ hz).ne'
  have e1 : Q1 (reconQ w z, reconP w z) = (State.ofVec w).ζ := by
    unfold Q1; rw [h1, h2]; field_simp
  have e2 : Q2 (reconQ w z, reconP w z) = (State.ofVec w).β₁ := by
    unfold Q2; rw [h1, h2, h3]; field_simp
  have e3 : Q3 (reconQ w z, reconP w z) = (State.ofVec w).β₂ := by
    unfold Q3; rw [h1, h2, h4]; field_simp
  funext k
  fin_cases k
  · show (Q1 _).re = w 0; rw [e1]; rfl
  · show (Q1 _).im = w 1; rw [e1]; rfl
  · show (Q2 _).re = w 2; rw [e2]; rfl
  · show (Q2 _).im = w 3; rw [e2]; rfl
  · show (Q3 _).re = w 4; rw [e3]; rfl
  · show (Q3 _).im = w 5; rw [e3]; rfl

lemma ddiv {f g : (Cfg × Cfg) → ℂ} {X : Cfg × Cfg} (hf : DifferentiableAt ℝ f X)
    (hg : DifferentiableAt ℝ g X) (h : g X ≠ 0) : DifferentiableAt ℝ (fun X => f X / g X) X := by
  have hi : DifferentiableAt ℝ (fun z : ℂ => z⁻¹) (g X) :=
    (differentiableAt_inv (𝕜 := ℂ) h).restrictScalars ℝ
  have h2 : DifferentiableAt ℝ (fun X => (g X)⁻¹) X := hi.comp X hg
  have e : (fun X => f X / g X) = fun X => f X * (g X)⁻¹ := by
    funext X; rw [div_eq_mul_inv]
  rw [e]
  exact hf.mul h2

lemma differentiableAt_Φ {X : (Cfg × Cfg)} (h0 : L1 X ≠ 0) : DifferentiableAt ℝ Φ X := by
  have d1 : DifferentiableAt ℝ (fun X => L1 X) X := L1.differentiableAt
  have d2 : DifferentiableAt ℝ (fun X => L2 X) X := L2.differentiableAt
  have d3 : DifferentiableAt ℝ (fun X => L3 X) X := L3.differentiableAt
  have d4 : DifferentiableAt ℝ (fun X => L4 X) X := L4.differentiableAt
  have dR : DifferentiableAt ℝ (fun X => ((bigR (L1 X) (L2 X) : ℝ) : ℂ)) X :=
    Complex.ofRealCLM.differentiableAt.comp X (dbigR d1 d2 h0)
  have q1 : DifferentiableAt ℝ Q1 X := by
    show DifferentiableAt ℝ (fun X => L2 X / L1 X) X; exact ddiv d2 d1 h0
  have q2 : DifferentiableAt ℝ Q2 X := by
    show DifferentiableAt ℝ (fun X => (bigR (L1 X) (L2 X) : ℂ) * L3 X / L1 X) X
    exact ddiv (dR.mul d3) d1 h0
  have q3 : DifferentiableAt ℝ Q3 X := by
    show DifferentiableAt ℝ (fun X => (bigR (L1 X) (L2 X) : ℂ) * L4 X / L1 X) X
    exact ddiv (dR.mul d4) d1 h0
  have re : ∀ {f : (Cfg × Cfg) → ℂ}, DifferentiableAt ℝ f X →
      DifferentiableAt ℝ (fun X => (f X).re) X :=
    fun hf => Complex.reCLM.differentiableAt.comp X hf
  have im : ∀ {f : (Cfg × Cfg) → ℂ}, DifferentiableAt ℝ f X →
      DifferentiableAt ℝ (fun X => (f X).im) X :=
    fun hf => Complex.imCLM.differentiableAt.comp X hf
  refine differentiableAt_pi.2 fun k => ?_
  fin_cases k
  · exact re q1
  · exact im q1
  · exact re q2
  · exact im q2
  · exact re q3
  · exact im q3

/-! ## Transversality -/

lemma line_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (z₀ v : F) :
    HasDerivAt (fun h : ℝ => z₀ + h • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z₀

/-- **Transversality.** If the derivative of the entrance state in the direction `v` is a
multiple of the time direction, then `v = 0`. -/
theorem eq_zero_of_dX (hBL : LBox ℓL LL ρL ΦL ΨL) {s₀ : LagrangeFrame.E3}
    (hs₀ : ‖s₀‖ + ℓL * ρL / LagrangeFrame.bL < ρL) (ha : boxPt ΨL s₀ 2 ≠ 0) {χ₀ : ℝ}
    {dX : LagrangeFrame.E3 × ℝ →L[ℝ] (Cfg × Cfg)}
    (hdX : HasFDerivAt (fun z : LagrangeFrame.E3 × ℝ => Xst ΨL z.1 z.2) dX (s₀, χ₀))
    (v : LagrangeFrame.E3 × ℝ) (c : ℝ) (h : dX v = c • nfield (Xst ΨL s₀ χ₀)) : v = 0 := by
  set z₀ : LagrangeFrame.E3 × ℝ := (s₀, χ₀)
  set w₀ := revLin (boxPt ΨL s₀)
  set e₀ := Complex.exp (χ₀ * Complex.I)
  have he₀ : e₀ ≠ 0 := Complex.exp_ne_zero _
  have hcurve : HasDerivAt (fun h : ℝ => Xst ΨL (z₀ + h • v).1 (z₀ + h • v).2) (dX v) 0 := by
    have hd : HasFDerivAt (fun z : LagrangeFrame.E3 × ℝ => Xst ΨL z.1 z.2) dX
        (z₀ + (0 : ℝ) • v) := by simpa using hdX
    exact hd.comp_hasDerivAt (0 : ℝ) (line_hasDerivAt z₀ v)
  -- the first Jacobi vector
  have hL1 : ∀ h : ℝ, L1 (Xst ΨL (z₀ + h • v).1 (z₀ + h • v).2)
      = Complex.exp (((χ₀ + h * v.2 : ℝ) : ℂ) * Complex.I) := by
    intro h
    unfold Xst
    rw [(L_recon _ _).1]
    simp [z₀]
  have hA : HasDerivAt (fun h : ℝ => L1 (Xst ΨL (z₀ + h • v).1 (z₀ + h • v).2))
      (L1 (dX v)) 0 := L1.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve
  have hB : HasDerivAt (fun h : ℝ => Complex.exp (((χ₀ + h * v.2 : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((χ₀ + 0 * v.2 : ℝ) : ℂ) * Complex.I) * ((v.2 : ℂ) * Complex.I)) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => χ₀ + h * v.2) v.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add χ₀
    have h2 := (h1.ofReal_comp.mul_const Complex.I).cexp
    simpa using h2
  have hAB : L1 (dX v) = e₀ * ((v.2 : ℂ) * Complex.I) := by
    have := hA.unique (by simpa only [hL1] using hB)
    rw [this]; simp [e₀]
  have hR0 : 0 < bigR e₀ ((State.ofVec w₀).ζ * e₀) := bigR_pos _ he₀
  set R₀ := bigR e₀ ((State.ofVec w₀).ζ * e₀)
  have hN : L1 (nfield (Xst ΨL s₀ χ₀)) = (State.ofVec w₀).β₁ * e₀ / (R₀ : ℂ) := by
    have : L1 (nfield (Xst ΨL s₀ χ₀)) = L3 (Xst ΨL s₀ χ₀) := by
      rw [L1_apply, L3_apply]; rfl
    rw [this]
    exact (L_recon _ _).2.2.1
  have hk : e₀ * ((v.2 : ℂ) * Complex.I) = (c : ℂ) * ((State.ofVec w₀).β₁ * e₀ / (R₀ : ℂ)) := by
    rw [← hAB, h, map_smul, hN, Complex.real_smul]
  have hRne : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR0.ne'
  have hk2 : (v.2 : ℂ) * Complex.I = (c : ℂ) * (State.ofVec w₀).β₁ / (R₀ : ℂ) := by
    apply mul_left_cancel₀ he₀
    rw [hk]; field_simp
  have hre := congrArg Complex.re hk2
  have hβ : ((State.ofVec w₀).β₁).re = -boxPt ΨL s₀ 2 := by
    show revLin (boxPt ΨL s₀) 2 = _
    rw [revLin_apply]
    simp [revSign]
  have hc : c = 0 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self, Complex.div_ofReal_re, zero_mul] at hre
    rw [hβ] at hre
    have : c * -boxPt ΨL s₀ 2 = 0 := by
      have h0 := hre.symm
      rw [div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · simpa using h0
      · exact absurd h0 hR0.ne'
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd (neg_eq_zero.1 h1) ha
  have hv2 : v.2 = 0 := by
    rw [hc, Complex.ofReal_zero, zero_mul, zero_div] at hk2
    rcases mul_eq_zero.1 hk2 with h1 | h1
    · exact Complex.ofReal_eq_zero.1 h1
    · exact absurd h1 Complex.I_ne_zero
  -- the reduced vector
  have hdv : dX v = 0 := by rw [h, hc, zero_smul]
  have hX0 : L1 (Xst ΨL s₀ χ₀) ≠ 0 := by
    unfold Xst; rw [(L_recon _ _).1]; exact he₀
  have hΦ := (differentiableAt_Φ hX0).hasFDerivAt
  have hC : HasDerivAt (fun h : ℝ => Φ (Xst ΨL (z₀ + h • v).1 (z₀ + h • v).2))
      (fderiv ℝ Φ (Xst ΨL s₀ χ₀) (dX v)) 0 := by
    have hd : HasFDerivAt Φ (fderiv ℝ Φ (Xst ΨL s₀ χ₀))
        (Xst ΨL (z₀ + (0 : ℝ) • v).1 (z₀ + (0 : ℝ) • v).2) := by simpa [z₀] using hΦ
    exact hd.comp_hasDerivAt (0 : ℝ) hcurve
  have hD : HasDerivAt (fun h : ℝ => revCL (boxPt ΨL (s₀ + h • v.1))) (revCL (dbox ΨL s₀ v.1)) 0 := by
    have h2 : HasDerivAt (fun h : ℝ => boxPt ΨL (s₀ + h • v.1)) (dbox ΨL s₀ v.1) 0 :=
      (hasFDerivAt_boxPt hBL hs₀).comp_hasDerivAt_of_eq (0 : ℝ) (line_hasDerivAt s₀ v.1)
        (by simp)
    exact revCL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have hEq : (fun h : ℝ => Φ (Xst ΨL (z₀ + h • v).1 (z₀ + h • v).2))
      = fun h : ℝ => revCL (boxPt ΨL (s₀ + h • v.1)) := by
    funext h
    unfold Xst
    rw [Φ_recon _ (Complex.exp_ne_zero _), revCL_apply]
    simp [z₀]
  rw [hEq] at hC
  have hval := hC.unique hD
  rw [hdv, map_zero] at hval
  have h1 : dbox ΨL s₀ v.1 = 0 := by
    have := congrArg revLin hval.symm
    rwa [revCL_apply, revLin_revLin, map_zero] at this
  have hv1 := dbox_inj h1
  exact Prod.ext hv1 hv2

end

end CollinearScattering.TangentInj
