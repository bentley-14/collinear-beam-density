/-
The derivative of the outcome map of the family of Lagrange ejections.

* `differentiableAt_recon`: the reconstruction `(w, z) ↦ (reconQ w z, reconP w z)` is
  differentiable at every point with `z ≠ 0`.
* `differentiableAt_Xst`: the entrance state `(s, χ) ↦ Xst ΨL s χ` is differentiable at every
  point strictly inside the box (the stable graph `ΨL` is differentiable there by `GraphC1`).
* `out_hasFDerivAt`: near a member strictly inside the box the outcome is `outV ∘ Xst`, so its
  derivative is the derivative of `outV` composed with the derivative of `Xst`, and the former
  is the limit of the velocity part of the linearized flow.
-/
import CollinearScattering.CollisionFamily
import CollinearScattering.GraphC1

open Filter Topology Set

namespace CollinearScattering.TangentDerivative

open Reduced GlobalGluing LagrangeEjection EjectionFamily FullImage FlowDeriv NewtonFlow
  OutgoingC1 CollisionOrbit CollisionMember CollisionFamily

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma differentiable_ofReal : Differentiable ℝ (fun x : ℝ => (x : ℂ)) :=
  Complex.ofRealCLM.differentiable

lemma differentiable_mk (k l : Fin 6) :
    Differentiable ℝ (fun w : Fin 6 → ℝ => (⟨w k, w l⟩ : ℂ)) := by
  have e : (fun w : Fin 6 → ℝ => (⟨w k, w l⟩ : ℂ))
      = fun w => (w k : ℂ) + (w l : ℂ) * Complex.I :=
    funext fun w => Complex.mk_eq_add_mul_I _ _
  rw [e]
  exact (differentiable_ofReal.comp (differentiable_apply k)).add
    ((differentiable_ofReal.comp (differentiable_apply l)).mul_const _)

lemma differentiableAt_bigR {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (h0 : f x ≠ 0) :
    DifferentiableAt ℝ (fun y => bigR (f y) (g y)) x := by
  have hfre : DifferentiableAt ℝ (fun y => (f y).re) x :=
    Complex.reCLM.differentiableAt.comp x hf
  have hfim : DifferentiableAt ℝ (fun y => (f y).im) x :=
    Complex.imCLM.differentiableAt.comp x hf
  have hgre : DifferentiableAt ℝ (fun y => (g y).re) x :=
    Complex.reCLM.differentiableAt.comp x hg
  have hgim : DifferentiableAt ℝ (fun y => (g y).im) x :=
    Complex.imCLM.differentiableAt.comp x hg
  have hI : DifferentiableAt ℝ (fun y => inertia (f y) (g y)) x := by
    unfold inertia
    simp only [Complex.normSq_apply]
    exact ((hfre.mul hfre).add (hfim.mul hfim)).add ((hgre.mul hgre).add (hgim.mul hgim))
  have hpos : 0 < inertia (f x) (g x) := inertia_pos (g x) h0
  have hs : DifferentiableAt ℝ (fun y => size (f y) (g y)) x := hI.sqrt hpos.ne'
  have hs0 : size (f x) (g x) ≠ 0 := (size_pos (g x) h0).ne'
  exact hs.mul (hs.sqrt hs0)

lemma differentiableAt_bodies_comp {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y => bodies (f y) (g y) i) x := by
  have h : DifferentiableAt ℝ (fun y => bodyCoef₁ i * f y + bodyCoef₂ i * g y) x :=
    (hf.const_mul _).add (hg.const_mul _)
  exact ofCL.differentiableAt.comp x h

/-- The reconstruction is differentiable at a point with `z₀ ≠ 0`. -/
theorem differentiableAt_recon {w₀ : Fin 6 → ℝ} {z₀ : ℂ} (hz : z₀ ≠ 0) :
    DifferentiableAt ℝ (fun x : (Fin 6 → ℝ) × ℂ => (reconQ x.1 x.2, reconP x.1 x.2))
      (w₀, z₀) := by
  have hζ : Differentiable ℝ (fun x : (Fin 6 → ℝ) × ℂ => (State.ofVec x.1).ζ) :=
    (differentiable_mk 0 1).comp differentiable_fst
  have hβ₁ : Differentiable ℝ (fun x : (Fin 6 → ℝ) × ℂ => (State.ofVec x.1).β₁) :=
    (differentiable_mk 2 3).comp differentiable_fst
  have hβ₂ : Differentiable ℝ (fun x : (Fin 6 → ℝ) × ℂ => (State.ofVec x.1).β₂) :=
    (differentiable_mk 4 5).comp differentiable_fst
  have hsnd : Differentiable ℝ (fun x : (Fin 6 → ℝ) × ℂ => x.2) := differentiable_snd
  have hZ₂ : Differentiable ℝ (fun x : (Fin 6 → ℝ) × ℂ => (State.ofVec x.1).ζ * x.2) :=
    hζ.mul hsnd
  have hRr : DifferentiableAt ℝ (fun x : (Fin 6 → ℝ) × ℂ =>
      bigR x.2 ((State.ofVec x.1).ζ * x.2)) (w₀, z₀) :=
    differentiableAt_bigR hsnd.differentiableAt hZ₂.differentiableAt hz
  have hR : DifferentiableAt ℝ (fun x : (Fin 6 → ℝ) × ℂ =>
      ((bigR x.2 ((State.ofVec x.1).ζ * x.2) : ℝ) : ℂ)) (w₀, z₀) :=
    differentiable_ofReal.differentiableAt.comp (w₀, z₀) hRr
  have hR0 : ((bigR z₀ ((State.ofVec w₀).ζ * z₀) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (bigR_pos _ hz).ne'
  have hV₁ : DifferentiableAt ℝ (fun x : (Fin 6 → ℝ) × ℂ =>
      (State.ofVec x.1).β₁ * x.2 / ((bigR x.2 ((State.ofVec x.1).ζ * x.2) : ℝ) : ℂ))
      (w₀, z₀) := by
      have hnum : DifferentiableAt ℝ (fun x : (Fin 6 → ℝ) × ℂ => (State.ofVec x.1).β₁ * x.2)
          (w₀, z₀) := (hβ₁.mul hsnd).differentiableAt
      simp only [div_eq_mul_inv]
      exact hnum.mul (hR.inv hR0)
  have hV₂ : DifferentiableAt ℝ (fun x : (Fin 6 → ℝ) × ℂ =>
      (State.ofVec x.1).β₂ * x.2 / ((bigR x.2 ((State.ofVec x.1).ζ * x.2) : ℝ) : ℂ))
      (w₀, z₀) := by
      have hnum : DifferentiableAt ℝ (fun x : (Fin 6 → ℝ) × ℂ => (State.ofVec x.1).β₂ * x.2)
          (w₀, z₀) := (hβ₂.mul hsnd).differentiableAt
      simp only [div_eq_mul_inv]
      exact hnum.mul (hR.inv hR0)
  refine DifferentiableAt.prodMk ?_ ?_
  · refine differentiableAt_pi.2 fun i => ?_
    unfold reconQ
    exact differentiableAt_bodies_comp hsnd.differentiableAt hZ₂.differentiableAt i
  · refine differentiableAt_pi.2 fun i => ?_
    unfold reconP
    exact differentiableAt_bodies_comp hV₁ hV₂ i

/-- The entrance state is differentiable in `(s, χ)` strictly inside the box. -/
theorem differentiableAt_Xst {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : LBox ℓL LL ρL ΦL ΨL) {s₀ : LagrangeFrame.E3}
    (hs₀ : ‖s₀‖ + ℓL * ρL / LagrangeFrame.bL < ρL) (χ₀ : ℝ) :
    DifferentiableAt ℝ (fun z : LagrangeFrame.E3 × ℝ => Xst ΨL z.1 z.2) (s₀, χ₀) := by
  have hΨ : DifferentiableAt ℝ ΨL s₀ :=
    ((GraphC1.box_stable_contDiffOn hBL).1 s₀ hs₀).1.hasFDerivAt.differentiableAt
  have h1 : DifferentiableAt ℝ (fun z : LagrangeFrame.E3 × ℝ => (ΨL z.1, z.1)) (s₀, χ₀) :=
    (hΨ.comp (s₀, χ₀) differentiableAt_fst).prodMk differentiableAt_fst
  have h2 : Differentiable ℝ (fun w : LagrangeFrame.E3 × LagrangeFrame.E3 =>
      revLin (Lminus.toVec + LagrangeFrame.frame.symm w)) :=
    (LinearMap.toContinuousLinearMap revLin).differentiable.comp
      ((differentiable_const _).add LagrangeFrame.frame.symm.differentiable)
  have hb : DifferentiableAt ℝ (fun z : LagrangeFrame.E3 × ℝ => revLin (boxPt ΨL z.1))
      (s₀, χ₀) := h2.differentiableAt.comp (s₀, χ₀) h1
  have he : DifferentiableAt ℝ (fun z : LagrangeFrame.E3 × ℝ =>
      Complex.exp (z.2 * Complex.I)) (s₀, χ₀) :=
    ((differentiable_ofReal.comp differentiable_snd).mul_const _).differentiableAt.cexp
  have hr := differentiableAt_recon (w₀ := revLin (boxPt ΨL s₀))
    (z₀ := Complex.exp (χ₀ * Complex.I)) (Complex.exp_ne_zero _)
  have h3 : DifferentiableAt ℝ (fun z : LagrangeFrame.E3 × ℝ =>
      (revLin (boxPt ΨL z.1), Complex.exp (z.2 * Complex.I))) (s₀, χ₀) := hb.prodMk he
  exact DifferentiableAt.comp (s₀, χ₀) hr h3

/-- **The derivative of the outcome map.** Near a member strictly inside the box the outcome is
`outV ∘ Xst`. Its derivative is `DV ∘ DX`, with `DX` the derivative of the entrance state and
`DV` the derivative of `outV`, the limit of the velocity part of the linearized flow. -/
theorem out_hasFDerivAt {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : LBox ℓL LL ρL ΦL ΨL) {s₀ : LagrangeFrame.E3} {χ₀ : ℝ} {q₀ p₀ : ℝ → Fin 3 → Pt}
    (hmem : IsMember ΨL s₀ χ₀ q₀ p₀) (hs₀ : ‖s₀‖ + ℓL * ρL / LagrangeFrame.bL < ρL) :
    ∃ (DX : LagrangeFrame.E3 × ℝ →L[ℝ] Cfg × Cfg) (DV : Cfg × Cfg →L[ℝ] Cfg),
      HasFDerivAt (fun z : LagrangeFrame.E3 × ℝ => Xst ΨL z.1 z.2) DX (s₀, χ₀) ∧
      HasFDerivAt outV DV (Xst ΨL s₀ χ₀) ∧
      HasFDerivAt (fun z : LagrangeFrame.E3 × ℝ => Out ΨL z.1 z.2) (DV.comp DX) (s₀, χ₀) ∧
      ∀ V, Tendsto (fun u => (dflow nfield Ufree 0 u (Xst ΨL s₀ χ₀) V).2) atTop
        (𝓝 (DV V)) := by
  obtain ⟨ψ, b, hej, -, hd⟩ := hmem.ejection
  obtain ⟨ts, hts, hq, hp⟩ := hmem.state
  have hfree : ∀ t, ts ≤ t → ∀ i j, i ≠ j → q₀ t i ≠ q₀ t j := fun t ht =>
    hej.collisionFree t (by linarith)
  have hv : ∀ t, ts ≤ t → HasDerivAt q₀ (p₀ t) t := fun t ht =>
    hasDerivAt_pi.2 fun i => hej.velocity t (by linarith) i
  have hn : ∀ t, ts ≤ t → HasDerivAt p₀ (accel 1 (fun _ => 1) (q₀ t)) t := fun t ht =>
    hasDerivAt_pi.2 fun i => hej.newton t (by linarith) i
  have hout : Tendsto p₀ atTop (𝓝 b) := tendsto_pi_nhds.2 hej.outgoing
  obtain ⟨DV, hDV, hlim, -⟩ := outgoing_hasFDerivAt hfree hv hn hout hd
  have hX : (q₀ ts, p₀ ts) = Xst ΨL s₀ χ₀ := by rw [hq, hp]; rfl
  rw [hX] at hDV hlim
  have hDX := (differentiableAt_Xst hBL hs₀ χ₀).hasFDerivAt
  refine ⟨_, DV, hDX, hDV, ?_, hlim⟩
  have heq : (fun z : LagrangeFrame.E3 × ℝ => Out ΨL z.1 z.2) =ᶠ[𝓝 (s₀, χ₀)]
      (outV ∘ fun z : LagrangeFrame.E3 × ℝ => Xst ΨL z.1 z.2) := by
    filter_upwards [eventually_member hBL hmem hs₀] with z hz
    obtain ⟨-, -, -, hO, -⟩ := member_of_forward hBL hz.1.le z.2 hz.2.1 hz.2.2.1 hz.2.2.2
    exact hO
  exact (hDV.comp (s₀, χ₀) hDX).congr_of_eventuallyEq heq

end

end CollinearScattering.TangentDerivative
