import CollinearScattering.EulerBendingError

namespace CollinearScattering.Reduced.EulerBendingError
open Set RestMargins
noncomputable section

def shift := 3*vE/4
def frame (y d : ℝ) : ℂ := ⟨y,(d+shift*y)/omega⟩
def lam : ℂ := ⟨vE/4,-omega⟩
def bending (s : State) := frame s.y s.d
def err (s : State) := frame (s.field.y-(vE*s.y+s.d))
    (s.field.d-(-6*Real.sqrt 2*s.y-vE/2*s.d))
def factor := (1+(1+shift)/omega)*(1+omega+shift)

theorem change_frame (s : State) :
    frame s.field.y s.field.d = lam * bending s + err s := by
  have hω : omega^2 = 6*Real.sqrt 2 - 9*vE^2/16 := by linarith [omega_sq,vE_sq]
  apply Complex.ext
  · change _ = vE/4*s.y - (-omega)*((s.d+shift*s.y)/omega) + _
    dsimp [frame,err,shift]
    field_simp [omega_pos.ne']; ring
  · change _ = vE/4*((s.d+shift*s.y)/omega) + (-omega)*s.y + _
    dsimp [frame,err,shift]
    field_simp [omega_pos.ne']
    ring_nf
    simp only [show omega^4 = (omega^2)^2 by ring, hω]
    ring

private theorem row_bound (s : State) (i j k : Fin 6) :
    |coeff s i*s.y+coeff s j*s.d+coeff s k*s.ell| ≤
      ‖coeff s‖ * (|s.y|+|s.d|+|s.ell|) := by
  have h (r : Fin 6) : |coeff s r| ≤ ‖coeff s‖ := norm_le_pi_norm (coeff s) r
  calc
    _ ≤ |coeff s i*s.y|+|coeff s j*s.d|+|coeff s k*s.ell| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      simp only [abs_mul, mul_add]
      gcongr <;> apply h

theorem err_bound (s : State) :
    ‖err s‖ ≤ factor * ‖coeff s‖ * (‖bending s‖+|s.ell|) := by
  let B := ‖coeff s‖*(|s.y|+|s.d|+|s.ell|)
  let Y := s.field.y-(vE*s.y+s.d)
  let D := s.field.d-(-6*Real.sqrt 2*s.y-vE/2*s.d)
  have hY : |Y| ≤ B := by dsimp [Y]; rw [(exact_rows s).1]; exact row_bound s 0 1 2
  have hD : |D| ≤ B := by dsimp [D]; rw [(exact_rows s).2]; exact row_bound s 3 4 5
  have hsh : 0 ≤ shift := by have h := vE_pos; unfold shift; positivity
  have hω := omega_pos
  have h1 : ‖err s‖ ≤ (1+(1+shift)/omega)*B := by
    calc ‖err s‖ ≤ |Y| + |(D+shift*Y)/omega| := Complex.norm_le_abs_re_add_abs_im _
         _ ≤ B+(B+shift*B)/omega := by
           rw [abs_div, abs_of_pos hω]
           apply add_le_add hY
           apply div_le_div_of_nonneg_right _ hω.le
           apply (abs_add_le _ _).trans
           rw [abs_mul, abs_of_nonneg hsh]
           exact add_le_add hD (mul_le_mul_of_nonneg_left hY hsh)
         _ = _ := by ring
  have hre : |s.y| ≤ ‖bending s‖ := Complex.abs_re_le_norm (bending s)
  have him : |(s.d+shift*s.y)/omega| ≤ ‖bending s‖ := Complex.abs_im_le_norm (bending s)
  rw [abs_div, abs_of_pos hω, div_le_iff₀ hω] at him
  have hd : |s.d| ≤ (omega+shift)*‖bending s‖ := by
    calc |s.d| = |(s.d+shift*s.y)-shift*s.y| := by simp
         _ ≤ |s.d+shift*s.y| + |shift*s.y| := abs_sub _ _
         _ ≤ _ := by
           rw [abs_mul,abs_of_nonneg hsh]
           linarith [mul_le_mul_of_nonneg_left hre hsh]
  have hb : |s.y|+|s.d|+|s.ell| ≤ (1+omega+shift)*(‖bending s‖+|s.ell|) := by
    nlinarith [mul_nonneg (add_nonneg hω.le hsh) (abs_nonneg s.ell)]
  calc _ ≤ _ := h1
       _ ≤ (1+(1+shift)/omega)*(‖coeff s‖*((1+omega+shift)*(‖bending s‖+|s.ell|))) := by
         apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
         positivity
       _ = _ := by unfold factor; ring

set_option maxHeartbeats 850000 in
/-- A finite physical orbit segment suffices. The measured coefficients in
the physical Euler chart are required to have the indicated exponential
tails. The right hand side is independent of residence time. -/
theorem passage {q : ℝ → State} {T c₁ c₂ κ₁ κ₂ : ℝ}
    (hT : 0 ≤ T) (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => (q t).y) (q t).field.y t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => (q t).d) (q t).field.d t)
    (hl : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => (q t).ell) (-((q t).v/2)*(q t).ell) t)
    (hv : ∀ t ∈ Icc 0 T, (q t).v ≤ -vE/2)
    (htail : ∀ s ∈ Icc 0 T, 2*factor*‖coeff (q (T-s))‖ ≤
      c₁*Real.exp (-κ₁*s)+c₂*Real.exp (-κ₂*(T-s))) :
    ‖Complex.exp (lam*T)*bending (q 0)-bending (q T)‖ ≤
      max ‖bending (q T)‖ |(q T).ell| * (Real.exp (c₁/κ₁+c₂/κ₂)-1) := by
  let η (s : ℝ) := (c₁*Real.exp (-κ₁*s)+c₂*Real.exp (-κ₂*(T-s)))/2
  apply ForcedBending.backward_slow_uniform (w := fun t => bending (q t)) (l := fun t => (q t).ell)
    (lam := lam) (T := T) (η := η) (μ := fun t => -((q t).v/2))
    (e := fun t => err (q t)) hT (by unfold η; fun_prop)
    (fun s _ => by dsimp [η]; positivity) h₁ h₂ hc₁ hc₂
    (fun s _ => by dsimp [η]; linarith)
  · intro t ht
    rw [← change_frame]
    have hy' := hy t ht
    have hd' := hd t ht
    have hg := hy'.ofReal_comp.fun_add ((((hd'.add (hy'.const_mul shift)).div_const omega).ofReal_comp).mul_const Complex.I)
    simpa only [bending,frame,Complex.mk_eq_add_mul_I,Function.comp_def,Pi.add_apply] using hg
  · intro s hs
    apply (err_bound _).trans
    apply mul_le_mul_of_nonneg_right _ (add_nonneg (norm_nonneg _) (abs_nonneg _))
    dsimp [η]
    linarith [htail s hs]
  · exact hl
  · intro t ht
    change vE/4 ≤ -((q t).v/2)
    linarith [hv t ht]

/-- On a single neighbourhood of Euler collision, a two-ended bound on
the physical state implies the estimate of `passage` for every residence time and all trial data.
The constants K and r are chosen before the segment, duration or tails. -/
theorem passage_of_state_tails :
    ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ ∀ {q : ℝ → State} {T C₁ C₂ κ₁ κ₂ : ℝ},
    0 ≤ T → 0 < κ₁ → 0 < κ₂ → 0 ≤ C₁ → 0 ≤ C₂ →
    (∀ t ∈ Icc 0 T, HasDerivAt (fun t => (q t).y) (q t).field.y t) →
    (∀ t ∈ Icc 0 T, HasDerivAt (fun t => (q t).d) (q t).field.d t) →
    (∀ t ∈ Icc 0 T, HasDerivAt (fun t => (q t).ell) (-((q t).v/2)*(q t).ell) t) →
    (∀ t ∈ Icc 0 T, ‖(q t).toVec-Eminus.toVec‖ < r) →
    (∀ s ∈ Icc 0 T, ‖(q (T-s)).toVec-Eminus.toVec‖ ≤
        C₁*Real.exp (-κ₁*s)+C₂*Real.exp (-κ₂*(T-s))) →
    ‖Complex.exp (lam*T)*bending (q 0)-bending (q T)‖ ≤
      max ‖bending (q T)‖ |(q T).ell| * (Real.exp ((K*C₁)/κ₁+(K*C₂)/κ₂)-1) := by
  obtain ⟨C,hC,hcoef⟩ := coeff_bound
  have hv : ContinuousAt (fun u => (State.ofVec u).v) Eminus.toVec := by
    unfold State.v State.N State.ofVec
    fun_prop (disch := positivity)
  have hb : (State.ofVec Eminus.toVec).v < -vE/2 := by
    change Eplus.rev.v < -vE/2
    rw [State.rev_v, Eplus_v]
    have h : √(5*√2) = vE := rfl
    rw [h]
    linarith [vE_pos]
  have hv' := hv.eventually_lt continuousAt_const hb
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hcoef.and hv')
  have hsh : 0 ≤ shift := by unfold shift; have h := vE_pos; positivity
  have hfac : 0 ≤ factor := by unfold factor; have ho := omega_pos; positivity
  let K := 2*factor*C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K,r,hK,hr,?_⟩
  intro q T C₁ C₂ κ₁ κ₂ hT h₁ h₂ hC₁ hC₂ hy hd hl hloc htail
  have hloc' (t) (ht : t ∈ Icc 0 T) := hball
    (show (q t).toVec ∈ Metric.ball Eminus.toVec r by simpa [dist_eq_norm] using hloc t ht)
  apply passage hT h₁ h₂ (mul_nonneg hK hC₁) (mul_nonneg hK hC₂) hy hd hl
    (fun t ht => by simpa only [State.ofVec_toVec] using (hloc' t ht).2.le)
  intro s hs
  have hc : ‖coeff (q (T-s))‖ ≤ C*‖(q (T-s)).toVec-Eminus.toVec‖ := by
    simpa only [State.ofVec_toVec] using (hloc' (T-s) ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩).1
  calc _ ≤ (2*factor)*(C*‖(q (T-s)).toVec-Eminus.toVec‖) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
       _ = K*‖(q (T-s)).toVec-Eminus.toVec‖ := by dsimp [K]; ring
       _ ≤ _ := by
         have h := mul_le_mul_of_nonneg_left (htail s hs) hK
         linarith only [h]

end
end CollinearScattering.Reduced.EulerBendingError
