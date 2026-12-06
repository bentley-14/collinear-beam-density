import CollinearScattering.RestPointMargins
import CollinearScattering.TimeReversal
import CollinearScattering.ForcedBending

/-! The actual reduced Newtonian field at Euler collision in the unit,
equal-mass chart. Elimination of b using the exact angular momentum yields
a multiplicative error estimate in (y,d,ell) for bending. -/
namespace CollinearScattering.Reduced.EulerBendingError
open Set Filter Topology
noncomputable section

def coeff (s : State) : Fin 6 → ℝ :=
  ![-(s.a+s.x*s.c)-vE, s.x^2, -s.x*s.N,
    6*Real.sqrt 2 - a0^2*s.N*s.rN*(s.iP^3+s.iM^3)-s.c^2,
    3/2*s.v-s.a+s.c*s.x+vE/2, -s.c*s.N]

private lemma last6 (a b c d e f : ℝ) : (![a,b,c,d,e,f] : Fin 6 → ℝ) 5 = f := rfl

theorem exact_rows (s : State) :
    s.field.y - (vE*s.y+s.d) = coeff s 0*s.y+coeff s 1*s.d+coeff s 2*s.ell ∧
    s.field.d - (-6*Real.sqrt 2*s.y-vE/2*s.d) =
      coeff s 3*s.y+coeff s 4*s.d+coeff s 5*s.ell := by
  have hb : s.N * s.ell = s.b+s.x*s.d-s.y*s.c := by
    unfold State.ell; field_simp [s.N_pos.ne']
  change s.d - (s.x*s.b+s.y*s.a) - _ = _ ∧
    s.N*s.rN*s.F2i+3/2*s.v*s.d-(s.c*s.b+s.d*s.a)-_ = _
  have he : s.b = s.N*s.ell-s.x*s.d+s.y*s.c := by linarith
  constructor <;> simp [coeff, last6, State.F2i] <;> rw [he] <;> ring

theorem coeff_zero : coeff Eminus = 0 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn : Eminus.N = 1 := Eplus_N
  have hr : Eminus.rN = 1 := Eplus_rN
  have hp : Eminus.iP = Real.sqrt 2 := Eplus_iP
  have hm : Eminus.iM = Real.sqrt 2 := Eplus_iM
  have hv : Eminus.v = -vE := (State.rev_v Eplus).trans (congrArg Neg.neg Eplus_v)
  have hx : Eminus.x = 0 := rfl
  have ha : Eminus.a = -vE := rfl
  have hc : Eminus.c = 0 := by change -(0:ℝ) = 0; simp
  have hcub : Real.sqrt 2 ^ 3 = 2*Real.sqrt 2 := by rw [pow_succ, h]
  funext i
  fin_cases i <;> simp [coeff, last6, hn,hr,hp,hm,hv,hx,ha,hc,hcub,a0_sq] <;> ring

private theorem coeff_diff :
    DifferentiableAt ℝ (fun u => coeff (State.ofVec u)) Eminus.toVec := by
  let p := Eminus.toVec
  have hN : (State.ofVec p).N ≠ 0 := (State.N_pos _).ne'
  have hP : 0 < (State.ofVec p).P := by change 0 < Eplus.rev.P; rw [State.rev_P, Eplus_P]; exact sq_pos_of_pos b0_pos
  have hM : 0 < (State.ofVec p).M := by change 0 < Eplus.rev.M; rw [State.rev_M, Eplus_M]; exact sq_pos_of_pos b0_pos
  have dN : DifferentiableAt ℝ (fun u => (State.ofVec u).N) p := by unfold State.N State.ofVec; fun_prop
  have dP : DifferentiableAt ℝ (fun u => (State.ofVec u).P) p := by unfold State.P State.ofVec; fun_prop
  have dM : DifferentiableAt ℝ (fun u => (State.ofVec u).M) p := by unfold State.M State.ofVec; fun_prop
  have dR := dN.sqrt hN
  have dI := (dP.sqrt hP.ne').inv (Real.sqrt_pos.mpr hP).ne'
  have dJ := (dM.sqrt hM.ne').inv (Real.sqrt_pos.mpr hM).ne'
  have dx : DifferentiableAt ℝ (fun u => (State.ofVec u).x) p := (differentiable_apply 0).differentiableAt
  have dy : DifferentiableAt ℝ (fun u => (State.ofVec u).y) p := (differentiable_apply 1).differentiableAt
  have da : DifferentiableAt ℝ (fun u => (State.ofVec u).a) p := (differentiable_apply 2).differentiableAt
  have dc : DifferentiableAt ℝ (fun u => (State.ofVec u).c) p := (differentiable_apply 4).differentiableAt
  have dd : DifferentiableAt ℝ (fun u => (State.ofVec u).d) p := (differentiable_apply 5).differentiableAt
  have dv : DifferentiableAt ℝ (fun u => (State.ofVec u).v) p := by
    simp only [State.v, div_eq_mul_inv]
    exact ((da.add (dx.mul dc)).add (dy.mul dd)).mul (dN.inv hN)
  change DifferentiableAt ℝ (fun u => coeff (State.ofVec u)) p
  rw [differentiableAt_pi]
  intro i
  have cst (a : ℝ) : DifferentiableAt ℝ (fun _ : Fin 6 → ℝ => a) p := differentiableAt_const a
  fin_cases i
  · exact ((da.add (dx.mul dc)).neg).sub (cst _)
  · exact dx.pow 2
  · exact dx.neg.mul dN
  · exact ((cst _).sub
      ((((cst _).mul dN).mul dR).mul ((dI.pow 3).add (dJ.pow 3)))).sub (dc.pow 2)
  · exact (((((cst _).mul dv).sub da).add (dc.mul dx)).add (cst _))
  · exact dc.neg.mul dN

/-- One uniform constant on a neighbourhood controls all six coefficient
errors by distance to the Euler collision state. -/
theorem coeff_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in 𝓝 Eminus.toVec,
    ‖coeff (State.ofVec u)‖ ≤ C * ‖u-Eminus.toVec‖ := by
  obtain ⟨C,hC,h⟩ := coeff_diff.isBigO_sub.exists_nonneg
  refine ⟨C,hC,?_⟩
  simpa [State.ofVec_toVec, coeff_zero] using h.bound

end
end CollinearScattering.Reduced.EulerBendingError
