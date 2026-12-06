/-
Newton's equations of three unit masses (`G = 1`) as a first order system on the phase space
`(Fin 3 → Pt) × (Fin 3 → Pt)`, in the form used by `FlowDeriv`: the field is smooth on the open
set of collision-free states, its solutions are the Newtonian motions, and its linearization is
`daccel`, so the solutions of the variational equation are Jacobi fields.
-/
import CollinearScattering.FlowDeriv
import CollinearScattering.FullImageSpine

open Set Filter Topology

namespace CollinearScattering.NewtonFlow

open FullImage FlowDeriv

/-- Configurations of three bodies. -/
abbrev Cfg := Fin 3 → Pt

/-- Phase space: positions and velocities. -/
abbrev PS := Cfg × Cfg

/-- Collision-free states. -/
def Ufree : Set PS := {X | ∀ i j, i ≠ j → X.1 i ≠ X.1 j}

/-- Newton's field for three unit masses with `G = 1`. -/
noncomputable def nfield (X : PS) : PS := (X.2, accel 1 (fun _ => 1) X.1)

/-- The pair force `d / |d|³`. -/
noncomputable def pf (d : Pt) : Pt := (1 / ‖d‖ ^ 3) • d

lemma accel_eq (x : Cfg) (i : Fin 3) :
    accel 1 (fun _ => 1) x i = ∑ j, if j = i then 0 else pf (x j - x i) := by
  simp [accel, pf]

lemma isOpen_Ufree : IsOpen Ufree := by
  have e : Ufree = ⋂ i, ⋂ j, {X : PS | i ≠ j → X.1 i ≠ X.1 j} := by
    ext X; simp [Ufree]
  rw [e]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases h : i = j
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, forall_const]
    exact isOpen_ne_fun ((continuous_apply i).comp continuous_fst)
      ((continuous_apply j).comp continuous_fst)

lemma contDiffAt_pf {d : Pt} (hd : d ≠ 0) : ContDiffAt ℝ 2 pf d := by
  have hn : ContDiffAt ℝ 2 (fun d : Pt => ‖d‖) d := contDiffAt_norm ℝ hd
  have h3 : ContDiffAt ℝ 2 (fun d : Pt => 1 / ‖d‖ ^ 3) d :=
    contDiffAt_const.div (hn.pow 3) (pow_ne_zero 3 (norm_ne_zero_iff.2 hd))
  exact h3.smul contDiffAt_id

lemma contDiffAt_nfield {X : PS} (hX : X ∈ Ufree) : ContDiffAt ℝ 2 nfield X := by
  refine contDiffAt_snd.prodMk (contDiffAt_pi.2 fun i => ?_)
  simp only [accel_eq]
  refine ContDiffAt.sum fun j _ => ?_
  by_cases h : j = i
  · simp only [h, if_true]; exact contDiffAt_const
  · simp only [h, if_false]
    have hlin : ContDiff ℝ 2 (fun Y : PS => Y.1 j - Y.1 i) :=
      ((contDiff_apply ℝ Pt j).comp contDiff_fst).sub ((contDiff_apply ℝ Pt i).comp contDiff_fst)
    exact ContDiffAt.comp (g := pf) (f := fun Y : PS => Y.1 j - Y.1 i) X
      (contDiffAt_pf (sub_ne_zero.2 (hX j i h))) hlin.contDiffAt

lemma contDiffOn_nfield : ContDiffOn ℝ 2 nfield Ufree := fun _ hX =>
  (contDiffAt_nfield hX).contDiffWithinAt

/-- The derivative of the pair force along a line. -/
lemma hasDerivAt_pf_line {d h : Pt} (hd : d ≠ 0) :
    HasDerivAt (fun ε : ℝ => pf (d + ε • h))
      ((1 / ‖d‖ ^ 3) • h - (3 * inner ℝ d h / ‖d‖ ^ 5) • d) 0 := by
  have hpos : (0 : ℝ) < ‖d‖ := norm_pos_iff.2 hd
  have hc : HasDerivAt (fun ε : ℝ => d + ε • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add d
  have hN := hc.norm_sq
  simp only [zero_smul, add_zero] at hN
  have hn : HasDerivAt (fun ε : ℝ => ‖d + ε • h‖) (inner ℝ d h / ‖d‖) 0 := by
    have hs := hN.sqrt (by
      have e0 : ‖d + (0 : ℝ) • h‖ = ‖d‖ := by rw [zero_smul, add_zero]
      rw [e0]; exact pow_ne_zero 2 hpos.ne')
    have e : (fun ε : ℝ => √(‖d + ε • h‖ ^ 2)) = fun ε : ℝ => ‖d + ε • h‖ :=
      funext fun ε => Real.sqrt_sq (norm_nonneg _)
    rw [e] at hs
    refine hs.congr_deriv ?_
    rw [zero_smul, add_zero, Real.sqrt_sq hpos.le]
    field_simp
  have h3 : HasDerivAt (fun ε : ℝ => 1 / ‖d + ε • h‖ ^ 3)
      (-(3 * inner ℝ d h / ‖d‖ ^ 5)) 0 := by
    have hp := hn.pow 3
    have hq := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hp
      (by simp only [Pi.pow_apply, zero_smul, add_zero]; exact pow_ne_zero 3 hpos.ne')
    refine hq.congr_deriv ?_
    simp only [Pi.pow_apply, zero_smul, add_zero]
    field_simp
    ring
  have hs := h3.smul hc
  simp only [zero_smul, add_zero] at hs
  refine hs.congr_deriv ?_
  rw [neg_smul, sub_eq_add_neg]

/-- The derivative of the Newtonian acceleration along a line is `daccel`. -/
lemma hasDerivAt_accel_line {x : Cfg} (hx : ∀ i j, i ≠ j → x i ≠ x j) (J : Cfg) (i : Fin 3) :
    HasDerivAt (fun ε : ℝ => accel 1 (fun _ => 1) (x + ε • J) i) (daccel 1 (fun _ => 1) x J i) 0 := by
  simp only [accel_eq]
  have e : daccel 1 (fun _ => 1) x J i = ∑ j, if j = i then (0 : Pt) else
      ((1 / ‖x j - x i‖ ^ 3) • (J j - J i) -
        (3 * inner ℝ (x j - x i) (J j - J i) / ‖x j - x i‖ ^ 5) • (x j - x i)) := by
    simp [daccel]
  rw [e]
  refine HasDerivAt.fun_sum fun j _ => ?_
  by_cases h : j = i
  · simp only [h, if_true]; exact hasDerivAt_const _ _
  · simp only [h, if_false]
    have hl := hasDerivAt_pf_line (h := J j - J i) (sub_ne_zero.2 (hx j i h))
    have e2 : (fun ε : ℝ => pf ((x + ε • J) j - (x + ε • J) i)) =
        fun ε : ℝ => pf (x j - x i + ε • (J j - J i)) := by
      funext ε; congr 1; simp only [Pi.add_apply, Pi.smul_apply]; module
    rw [e2]
    exact hl

/-- The linearized Newton field. -/
noncomputable def dfield (X V : PS) : PS := (V.2, fun i => daccel 1 (fun _ => 1) X.1 V.1 i)

lemma fderiv_nfield {X : PS} (hX : X ∈ Ufree) (V : PS) :
    fderiv ℝ nfield X V = dfield X V := by
  have hd : DifferentiableAt ℝ nfield X :=
    (contDiffAt_nfield hX).differentiableAt (by norm_num)
  have hline : HasDerivAt (fun ε : ℝ => X + ε • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add X
  have h1 : HasDerivAt (fun ε : ℝ => nfield (X + ε • V)) (fderiv ℝ nfield X V) 0 := by
    have hd' : HasFDerivAt nfield (fderiv ℝ nfield X) (X + (0 : ℝ) • V) := by
      simpa using hd.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℝ) hline
  have h2 : HasDerivAt (fun ε : ℝ => nfield (X + ε • V)) (dfield X V) 0 := by
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V.2).const_add X.2
    · refine hasDerivAt_pi.2 fun i => ?_
      have := hasDerivAt_accel_line hX V.1 i
      simpa using this
  exact h1.unique h2

/-! ## Solutions -/

/-- A Newtonian motion on `[l, r]` is a solution of the field in `Ufree`. -/
lemma isSolIn_of_newton {q p : ℝ → Cfg} {l r : ℝ}
    (hfree : ∀ t ∈ Icc l r, ∀ i j, i ≠ j → q t i ≠ q t j)
    (hv : ∀ t ∈ Icc l r, ∀ i, HasDerivAt (fun s => q s i) (p t i) t)
    (ha : ∀ t ∈ Icc l r, ∀ i, HasDerivAt (fun s => p s i) (accel 1 (fun _ => 1) (q t) i) t) :
    IsSolIn nfield Ufree l r (fun t => (q t, p t)) :=
  ⟨fun t ht => (hasDerivAt_pi.2 (hv t ht)).prodMk (hasDerivAt_pi.2 (ha t ht)),
    fun t ht => hfree t ht⟩

/-- The components of a solution of the field form a Newtonian motion. -/
lemma newton_of_hasDerivAt {y : ℝ → PS} {t : ℝ} (hy : HasDerivAt y (nfield (y t)) t) :
    (∀ i, HasDerivAt (fun s => (y s).1 i) ((y t).2 i) t) ∧
      ∀ i, HasDerivAt (fun s => (y s).2 i) (accel 1 (fun _ => 1) (y t).1 i) t :=
  ⟨hasDerivAt_pi.1 (by simpa [nfield] using hy.hasFDerivAt.fst.hasDerivAt),
    hasDerivAt_pi.1 (by simpa [nfield] using hy.hasFDerivAt.snd.hasDerivAt)⟩

/-- The components of a solution of the variational equation form a Jacobi field. -/
lemma jacobi_of_hasDerivAt {y w : ℝ → PS} {t : ℝ} (hyt : y t ∈ Ufree)
    (hw : HasDerivAt w (fderiv ℝ nfield (y t) (w t)) t) :
    (∀ i, HasDerivAt (fun s => (w s).1 i) ((w t).2 i) t) ∧
      ∀ i, HasDerivAt (fun s => (w s).2 i) (daccel 1 (fun _ => 1) (y t).1 (w t).1 i) t := by
  rw [fderiv_nfield hyt] at hw
  exact ⟨hasDerivAt_pi.1 (by simpa [dfield] using hw.hasFDerivAt.fst.hasDerivAt),
    hasDerivAt_pi.1 (by simpa [dfield] using hw.hasFDerivAt.snd.hasDerivAt)⟩

end CollinearScattering.NewtonFlow
