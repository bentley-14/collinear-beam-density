import CollinearScattering.ChainJoinContinuity
import CollinearScattering.FlowDeriv

/-!
# Joint continuity of the orbit of a certified family in `(σ, t)`

The lemma `ChainJoinContinuity.JointContinuity` for `CertifiedFamily.Q`, from the flow
continuity of `FlowDeriv`.

Time is made a variable by scaling: for the field `G (y, τ) = (τ fieldVec y, 0)` on
`Reg × ℝ`, the curve `s ↦ (Q σ (t s), t)` is a solution on `[0, 1]`, so
`Q σ t = (flow G (Reg × ℝ) 0 1 (Q σ 0, t)).1`. The time-`1` flow of `G` is `C¹` on its open set
of good initial values (`FlowDeriv.contDiffOn_flow`, `isOpen_good`), and `σ ↦ Q σ 0` is
continuous; hence joint continuity, for all `t ∈ ℝ` at once.

* `jointContinuity_of_sol`: for any family of solutions through regular states with a
  continuous value at time `0`.
* `CertifiedFamily.jointContinuity`: for a certified family (`Q σ 0 = x σ 0` by `hpast`, `hx₀`;
  continuity by `hxc`).
-/

open Set Filter Topology

namespace CollinearScattering.ChainJointContinuity

open CollinearScattering.Reduced CollinearScattering.FlowDeriv
open CollinearScattering.ChainJoinContinuity CollinearScattering.RotationContinuityChain

/-- The time scaled field on `ℝ⁶ × ℝ`. -/
noncomputable def G (z : (Fin 6 → ℝ) × ℝ) : (Fin 6 → ℝ) × ℝ := (z.2 • fieldVec z.1, 0)

/-- Its domain: regular states, any time scale. -/
def U' : Set ((Fin 6 → ℝ) × ℝ) := {w | (State.ofVec w).Regular} ×ˢ univ

lemma toVec_ofVec (w : Fin 6 → ℝ) : (State.ofVec w).toVec = w := by
  funext i
  fin_cases i <;> rfl

lemma isOpen_U' : IsOpen U' := FlowTaylor.isOpen_regular.prod isOpen_univ

lemma contDiffOn_G : ContDiffOn ℝ 2 G U' := by
  have h1 : ContDiffOn ℝ 2 (fun z : (Fin 6 → ℝ) × ℝ => fieldVec z.1) U' :=
    FlowTaylor.contDiffOn_two_fieldVec.comp contDiffOn_fst fun z hz => hz.1
  exact (contDiffOn_snd.smul h1).prodMk contDiffOn_const

/-- **Joint continuity for a family of solutions.** If every `Q σ`, `σ ∈ I`, is a solution
through regular states and `σ ↦ Q σ 0` is continuous on `I`, then `(σ, t) ↦ Q σ t` is
continuous on `I × ℝ`. -/
theorem jointContinuity_of_sol {I : Set ℝ} {Q : ℝ → ℝ → Fin 6 → ℝ}
    (hQ : ∀ σ ∈ I, IsSol fun t => State.ofVec (Q σ t))
    (h0 : ContinuousOn (fun σ => Q σ 0) I) : JointContinuity I Q := by
  -- the scaled solution
  have hY : ∀ σ ∈ I, ∀ t : ℝ,
      IsSolIn G U' 0 1 (fun s => (Q σ (t * s), t)) := by
    intro σ hσ t
    refine ⟨fun s _ => ?_, fun s _ => ⟨(hQ σ hσ).reg (t * s), mem_univ _⟩⟩
    have h1 := (hQ σ hσ).hasDerivAt_toVec (t * s)
    simp only [toVec_ofVec] at h1
    have h2 := h1.scomp s ((hasDerivAt_id s).const_mul t)
    have h3 := h2.prodMk (hasDerivAt_const s t)
    simp only [mul_one] at h3
    exact h3
  have hgood : ∀ σ ∈ I, ∀ t : ℝ, (Q σ 0, t) ∈ Good G U' 0 1 := fun σ hσ t =>
    ⟨_, by simp, hY σ hσ t⟩
  have hrep : ∀ σ ∈ I, ∀ t : ℝ, Q σ t = (flow G U' 0 1 (Q σ 0, t)).1 := by
    intro σ hσ t
    have h := fsol_eqOn (x := (Q σ 0, t)) isOpen_U' contDiffOn_G (hY σ hσ t) (by simp) 1 ⟨zero_le_one, le_rfl⟩
    show Q σ t = (fsol G U' 0 1 (Q σ 0, t) 1).1
    rw [h, mul_one]
  have hflow := contDiffOn_flow isOpen_U' contDiffOn_G (zero_le_one' ℝ)
  have hopen := isOpen_good isOpen_U' contDiffOn_G (zero_le_one' ℝ)
  have hin : ContinuousOn (fun p : ℝ × ℝ => (Q p.1 0, p.2)) (I ×ˢ univ) :=
    (h0.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd
  have hc : ContinuousOn (fun p : ℝ × ℝ => (flow G U' 0 1 (Q p.1 0, p.2)).1) (I ×ˢ univ) := by
    intro p hp
    have hat : ContinuousAt (flow G U' 0 1) (Q p.1 0, p.2) :=
      (hflow.continuousOn.continuousAt (hopen.mem_nhds (hgood p.1 hp.1 p.2)))
    exact ContinuousAt.comp_continuousWithinAt (g := fun z => (flow G U' 0 1 z).1)
      (f := fun p : ℝ × ℝ => (Q p.1 0, p.2)) (continuous_fst.continuousAt.comp hat) (hin p hp)
  exact hc.congr fun p hp => hrep p.1 hp.1 p.2

section Family

variable {X₁ Y₁ X₂ Y₂ : Type*}
  [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
  [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]

/-- **The orbit of a certified family is jointly continuous in `(σ, t)`.** -/
theorem CertifiedFamily.jointContinuity {I : Set ℝ} (F : CertifiedFamily X₁ Y₁ X₂ Y₂ I) :
    JointContinuity I F.Q :=
  jointContinuity_of_sol F.hQ ((F.hxc 0 (Nat.zero_le _)).congr fun σ hσ => by
    show F.Q σ 0 = F.x σ 0
    rw [F.hpast σ hσ 0 le_rfl, F.hx₀ σ hσ])

end Family

end CollinearScattering.ChainJointContinuity
