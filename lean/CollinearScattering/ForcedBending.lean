import CollinearScattering.AmplitudePhase
import CollinearScattering.CollisionFlow
import CollinearScattering.PassageBVP

/-! Terminal-data estimates for the forced Euler bending equation.
The direction of integration matters because the exit slow coefficient is
given, while the bending coordinate at beam entry is the shooting unknown. -/
namespace CollinearScattering.ForcedBending
open Set MeasureTheory

/-- For z' = λz + gℓ + e, ℓ' = νℓ + k, the change w = z - Hℓ
removes the linear forcing, leaving e - Hk. -/
theorem shear {z l e k : ℝ → ℂ} {lam nu g : ℂ} (hgap : nu ≠ lam)
    {t : ℝ} (hz : HasDerivAt z (lam*z t + g*l t + e t) t)
    (hl : HasDerivAt l (nu*l t + k t) t) :
    let H := g/(nu-lam)
    HasDerivAt (fun s => z s - H*l s)
      (lam*(z t-H*l t) + (e t-H*k t)) t := by
  dsimp
  convert hz.sub (hl.const_mul (g/(nu-lam))) using 1
  all_goals try rfl
  field_simp [sub_ne_zero.mpr hgap]
  ring

/-- The exact angular momentum equation supplies the terminal bound for a
signed fast coordinate, including a crossing family in which it vanishes. -/
theorem fast_weight {l μ : ℝ → ℝ} {d T : ℝ}
    (h : ∀ t ∈ Icc 0 T, HasDerivAt l (μ t*l t) t)
    (hm : ∀ t ∈ Icc 0 T, d ≤ μ t) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Real.exp (d*s) * |l (T-s)| ≤ |l T| := by
  let g (r : ℝ) := Real.exp (d*r)*l (T-r)
  have hg (r : ℝ) (hr : r ∈ Icc 0 T) :
      HasDerivAt g ((d-μ (T-r))*g r) r := by
    have ht : T-r ∈ Icc 0 T := ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
    have hd : HasDerivAt (fun x : ℝ => T-x) (-1) r := by simpa using (hasDerivAt_id r).const_sub T
    have u := (((hasDerivAt_id r).const_mul d).exp).mul ((h _ ht).comp r hd)
    convert u using 1 <;> first | rfl | (simp [g, Function.comp_def]; try ring)
  have hg2 (r : ℝ) (hr : r ∈ Icc 0 T) :
      HasDerivAt (fun x => (g x)^2) (2*(d-μ (T-r))*(g r)^2) r := by
    convert (hg r hr).pow 2 using 1
    all_goals try rfl
    ring
  have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0:ℝ) T)
    (fun r hr => (hg2 r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hg2 r (interior_subset hr)).hasDerivWithinAt)
    (fun r hr => by
      have hr' : r ∈ Icc 0 T := interior_subset hr
      have hu := hm (T-r) ⟨sub_nonneg.mpr hr'.2, sub_le_self _ hr'.1⟩
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg (g r)))
  have hsq := ha (left_mem_Icc.mpr (hs.1.trans hs.2)) hs hs.1
  have hab : |g s| ≤ |g 0| := sq_le_sq.mp hsq
  simpa [g, abs_mul, abs_of_pos (Real.exp_pos _)] using hab

/-- Applied to the physical reduced flow with angular momentum ℓ. -/
theorem physical_fast_weight {q : ℝ → Reduced.State} (h : Reduced.IsSol q)
    {d T s : ℝ} (hv : ∀ t ∈ Icc 0 T, (q t).v ≤ -2*d) (hs : s ∈ Icc 0 T) :
    Real.exp (d*s) * |(q (T-s)).ell| ≤ |(q T).ell| :=
  fast_weight (fun t _ => h.hasDerivAt_ell t) (fun t ht => by linarith [hv t ht]) hs

/-- In reversed residence time s, the forcing budget η(s) bounds the
post-shear error by η(s)(|w|+|ℓ|). The transported fast coordinate stays
bounded by K. No division by w and no nonvanishing assumption on w. -/
theorem backward_slow {w e l : ℝ → ℂ} {lam : ℂ} {T K : ℝ} {η : ℝ → ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hc : Continuous η)
    (hn : ∀ s ∈ Icc 0 T, 0 ≤ η s)
    (hw : ∀ t ∈ Icc 0 T, HasDerivAt w (lam*w t + e t) t)
    (he : ∀ s ∈ Icc 0 T, ‖e (T-s)‖ ≤ η s * (‖w (T-s)‖ + ‖l (T-s)‖))
    (hl : ∀ s ∈ Icc 0 T, ‖Complex.exp (lam*s)‖ * ‖l (T-s)‖ ≤ K) :
    ‖Complex.exp (lam*T) * w 0 - w T‖ ≤
      max ‖w T‖ K * (Real.exp (∫ s in (0:ℝ)..T, 2*η s) - 1) := by
  let f (s : ℝ) : ℂ × ℝ := (Complex.exp (lam*s) * w (T-s), K)
  let v (s : ℝ) : ℂ × ℝ := (-Complex.exp (lam*s) * e (T-s), 0)
  have d (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt f (v s) s := by
    have hs' : T-s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    have hcpx : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have hd : HasDerivAt (fun x : ℝ => T-x) (-1) s := by simpa using (hasDerivAt_id s).const_sub T
    have hz := (((hcpx.const_mul lam).cexp).mul ((hw _ hs').scomp s hd))
    have hz' : HasDerivAt (fun x : ℝ => Complex.exp (lam*x) * w (T-x))
        (-Complex.exp (lam*s) * e (T-s)) s := by
      convert hz using 1
      all_goals try rfl
      simp only [mul_one, neg_smul, one_smul, Function.comp_apply]
      ring
    exact hz'.prodMk (hasDerivAt_const s K)
  have bound (s : ℝ) (hs : s ∈ Icc 0 T) : ‖v s‖ ≤ 2*η s*‖f s‖ := by
    simp only [v, f, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
      norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hK]
    rw [max_eq_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    let c := ‖Complex.exp (lam*s)‖
    change c * ‖e (T-s)‖ ≤ 2*η s*max (c*‖w (T-s)‖) K
    calc
      _ ≤ c*(η s*(‖w (T-s)‖+‖l (T-s)‖)) :=
        mul_le_mul_of_nonneg_left (he s hs) (norm_nonneg _)
      _ = η s*(c*‖w (T-s)‖+c*‖l (T-s)‖) := by ring
      _ ≤ η s*(max (c*‖w (T-s)‖) K + max (c*‖w (T-s)‖) K) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) ((hl s hs).trans (le_max_right _ _))) (hn s hs)
      _ = _ := by ring
  have h := (norm_le_exp_integral (f := f) (f' := v) (η := fun s => 2*η s)
    (continuous_const.mul hc) (fun s hs => mul_nonneg (by norm_num) (hn s hs))
    d bound T (right_mem_Icc.mpr hT)).2
  simpa [f, Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hK] using h

/-- Duration-independent terminal-data estimate, allowing signed angular
momentum and a forcing coefficient with separate entrance and exit tails. -/
theorem backward_slow_uniform {w e : ℝ → ℂ} {l μ : ℝ → ℝ} {lam : ℂ}
    {T c₁ c₂ κ₁ κ₂ : ℝ} {η : ℝ → ℝ}
    (hT : 0 ≤ T) (hc : Continuous η) (hn : ∀ s ∈ Icc 0 T, 0 ≤ η s)
    (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (htail : ∀ s ∈ Icc 0 T, 2*η s ≤ c₁*Real.exp (-κ₁*s) + c₂*Real.exp (-κ₂*(T-s)))
    (hw : ∀ t ∈ Icc 0 T, HasDerivAt w (lam*w t + e t) t)
    (he : ∀ s ∈ Icc 0 T, ‖e (T-s)‖ ≤ η s * (‖w (T-s)‖ + |l (T-s)|))
    (hl : ∀ t ∈ Icc 0 T, HasDerivAt l (μ t*l t) t) (hm : ∀ t ∈ Icc 0 T, lam.re ≤ μ t) :
    ‖Complex.exp (lam*T)*w 0-w T‖ ≤
      max ‖w T‖ |l T| * (Real.exp (c₁/κ₁+c₂/κ₂)-1) := by
  have hb := backward_slow (l := fun t => (l t : ℂ)) hT (abs_nonneg (l T)) hc hn hw
    (fun s hs => by simpa [Real.norm_eq_abs] using he s hs)
    (fun s hs => by
      simpa [Complex.norm_exp, Complex.mul_re, Real.norm_eq_abs] using
        (fast_weight hl hm hs))
  have hi := PassageBVP.abs_integral_le_of_two_exp (f := fun s => 2*η s) hT h₁ h₂ hc₁ hc₂
    (fun s hs => by rw [abs_of_nonneg (mul_nonneg (by norm_num) (hn s hs))]; exact htail s hs)
  exact hb.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.exp_le_exp.mpr ((le_abs_self _).trans hi)) _)
    (le_trans (norm_nonneg _) (le_max_left _ _)))

end CollinearScattering.ForcedBending
