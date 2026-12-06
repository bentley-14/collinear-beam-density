import CollinearScattering.OrbitsInBalls
import CollinearScattering.LagrangeSide

/-!
# Ejections with Euler limiting shape tend to the Euler ejection point

The Euler analogue of `LagrangeEjection.lean` and of
`OrbitsInBalls.lagrange_collision_forwardOrbit`. Three unit masses, `G = 1`.

* `euler0`: the collinear configuration of unit size, centre of mass `0`, body `1` (the middle
  body) at the origin, bodies `0` and `2` on the first axis.
* `tendsto_Eplus_of_flow`: a curve of states that moves along the reduced field with speed factor
  `k = θ'`, `θ → -∞`, with `G ≥ 0`, `v ≥ 0` and shape `ζ → 0`, tends to `Eplus`.
* `ejection_tendsto_Eplus`, `ejection_tendsto_Eplus_of_distinct`: (E1) for an ejection whose
  limiting configuration `L` has its middle body at the origin and bodies `0`, `2` distinct.
* `euler_ejection_tendsto_Eplus`: (E1) for the limiting configuration `rot ψ euler0`.
* `ejection_backwardOrbit_Eplus`, `euler_ejection_backwardOrbit`: (E2) in the rescaled time of the
  ejection the reduced orbit tends to `Eplus` as `θ → -∞` and, shifted in time, is a backward
  orbit of the adapted fields at `Eplus` in any closed ball (no time reversal).

The route is the one of `LagrangeEjection.tendsto_Lplus_of_flow`: at the Euler shape `ζ = 0` one
has `N = 1` and `√N U = b0 + 2/b0 = 5√2/2`, so the limit of `v' = 2 G/N + √N U - v²/2` being zero
gives `G/N → 0`, `ℓ → 0`, `ζ' → 0` and `v² → 5√2`.
-/

namespace CollinearScattering.EulerEjection

open Set Filter Topology Reduced LagrangeEjection

noncomputable section

/-! ## The Euler configuration -/

/-- The collinear configuration of unit size with centre of mass `0` and body `1` in the middle,
at the origin. -/
def euler0 : Fin 3 → Pt :=
  ![!₂[-(1 / √2), 0], !₂[0, 0], !₂[1 / √2, 0]]

lemma toC_euler0_zero : toC (euler0 0) = ⟨-(1 / √2), 0⟩ := rfl
lemma toC_euler0_one : toC (euler0 1) = ⟨0, 0⟩ := rfl
lemma toC_euler0_two : toC (euler0 2) = ⟨1 / √2, 0⟩ := rfl

/-- `euler0` has size `1`. -/
lemma configSize_euler0 : configSize euler0 = 1 := by
  have e : ∑ i, ‖euler0 i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_three]
    simp only [euler0, EuclideanSpace.norm_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Real.norm_eq_abs, sq_abs]
    norm_num
  unfold configSize
  rw [e, Real.sqrt_one]

/-- The centre of mass of `euler0` is the origin. -/
lemma sum_euler0 : euler0 0 + euler0 1 + euler0 2 = 0 := by
  apply toC_injective
  rw [map_add, map_add, toC_euler0_zero, toC_euler0_one, toC_euler0_two, map_zero]
  apply Complex.ext <;> simp

lemma rot_euler0_one (ψ : ℝ) : rot ψ (euler0 1) = 0 := by
  apply toC_injective
  rw [LagrangeSide.toC_rot, toC_euler0_one, map_zero]
  exact mul_eq_zero_of_right _ (Complex.ext rfl rfl)

lemma rot_euler0_ne (ψ : ℝ) : rot ψ (euler0 0) ≠ rot ψ (euler0 2) := by
  intro h
  have h1 := congrArg toC h
  rw [LagrangeSide.toC_rot, LagrangeSide.toC_rot] at h1
  have h2 := mul_left_cancel₀ (Complex.exp_ne_zero _) h1
  rw [toC_euler0_zero, toC_euler0_two] at h2
  have h3 := congrArg Complex.re h2
  try simp only at h3
  have hs : (0 : ℝ) < 1 / √2 := by positivity
  linarith

/-! ## The Euler ejection point -/

lemma Eplus_regular : Eplus.Regular := by
  refine ⟨?_, ?_⟩
  · rw [Eplus_P]; exact pow_pos b0_pos 2
  · rw [Eplus_M]; exact pow_pos b0_pos 2

lemma Eplus_U : Eplus.rN * (b0 + Eplus.iP + Eplus.iM) = 5 * √2 / 2 := by
  rw [Eplus_rN, Eplus_iP, Eplus_iM, b0_eq]
  ring

/-- **Convergence to the Euler ejection point, for a curve of states.** Let `S` move along the
reduced field on `(0, T]` with positive speed factor `k`, the derivative of a time `θ` that tends
to `-∞` at `0⁺`. Assume `G ≥ 0` and `v ≥ 0` along `S`, and that the shape `ζ` tends to `0`.
Then `S` tends to `Eplus`. -/
theorem tendsto_Eplus_of_flow {S : ℝ → State} {k θ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hflow : ∀ t ∈ Ioc 0 T, FlowAt S (k t) t) (hk : ∀ t ∈ Ioc 0 T, 0 < k t)
    (hθ : ∀ t ∈ Ioc 0 T, HasDerivAt θ (k t) t) (hθlim : Tendsto θ (𝓝[>] 0) atBot)
    (hG : ∀ t ∈ Ioc 0 T, 0 ≤ (S t).G) (hv : ∀ t ∈ Ioc 0 T, 0 ≤ (S t).v)
    (hx : Tendsto (fun t => (S t).x) (𝓝[>] 0) (𝓝 0))
    (hy : Tendsto (fun t => (S t).y) (𝓝[>] 0) (𝓝 0)) :
    TendstoState S (𝓝[>] 0) Eplus := by
  have hIoc : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 T := Ioc_mem_nhdsGT hT
  have hshape : TendstoState
      (fun t => (⟨(S t).x, (S t).y, Eplus.a, Eplus.b, Eplus.c, Eplus.d⟩ : State))
      (𝓝[>] 0) Eplus :=
    ⟨hx, hy, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
  have hNlim : Tendsto (fun t => (S t).N) (𝓝[>] 0) (𝓝 1) := by
    have h1 := hshape.tendsto_N
    rw [Eplus_N] at h1
    exact h1
  have hQlim : Tendsto (fun t => (S t).rN * (b0 + (S t).iP + (S t).iM)) (𝓝[>] 0)
      (𝓝 (5 * √2 / 2)) := by
    have h1 := hshape.tendsto_rN.mul
      (((hshape.tendsto_iP Eplus_regular.1).const_add b0).add
        (hshape.tendsto_iM Eplus_regular.2))
    rw [Eplus_U] at h1
    exact h1
  -- the radial velocity is monotone and has a limit
  have hvd : ∀ t ∈ Ioc 0 T, HasDerivAt (fun u => (S u).v) (k t * rate (S t)) t :=
    fun t ht => (hflow t ht).hasDerivAt_v
  have hvmono : MonotoneOn (fun u => (S u).v) (Ioc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 T)
    · exact fun t ht => (hvd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hvd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hvd t ht').deriv]
      exact mul_nonneg (hk t ht').le (rate_nonneg (S t) (hG t ht'))
  obtain ⟨vs, hvlim, hvs0, -⟩ := exists_tendsto_of_monotoneOn hT hvmono hv
  -- `G/N` is monotone and has a limit
  have hgd : ∀ t ∈ Ioc 0 T, HasDerivAt (fun u => (S u).G / (S u).N)
      (k t * ((S t).v * ((S t).G / (S t).N))) t := fun t ht => (hflow t ht).hasDerivAt_g
  have hg0 : ∀ t ∈ Ioc 0 T, 0 ≤ (S t).G / (S t).N :=
    fun t ht => div_nonneg (hG t ht) (S t).N_pos.le
  have hgmono : MonotoneOn (fun u => (S u).G / (S u).N) (Ioc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 T)
    · exact fun t ht => (hgd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hgd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hgd t ht').deriv]
      exact mul_nonneg (hk t ht').le (mul_nonneg (hv t ht') (hg0 t ht'))
  obtain ⟨gs, hglim, -, -⟩ := exists_tendsto_of_monotoneOn hT hgmono hg0
  -- the derivative of `v` in the rescaled time has a limit, which must be zero
  have hrlim : Tendsto (fun t => rate (S t)) (𝓝[>] 0)
      (𝓝 (2 * gs + 5 * √2 / 2 - vs ^ 2 / 2)) :=
    ((hglim.const_mul 2).add hQlim).sub ((hvlim.pow 2).div_const 2)
  have hw_le : 2 * gs + 5 * √2 / 2 - vs ^ 2 / 2 ≤ 0 :=
    limit_nonpos_of_bddBelow (F := fun u => (S u).v) (f := fun t => rate (S t)) hT hk hθ hθlim
      hvd hv hrlim
  have hr0 : ∀ t ∈ Ioc 0 T, 0 ≤ rate (S t) := fun t ht => rate_nonneg (S t) (hG t ht)
  have hw_ge : 0 ≤ 2 * gs + 5 * √2 / 2 - vs ^ 2 / 2 := ge_of_tendsto hrlim (hIoc.mono hr0)
  have hw : 2 * gs + 5 * √2 / 2 - vs ^ 2 / 2 = 0 := le_antisymm hw_le hw_ge
  rw [hw] at hrlim
  -- the three terms tend to zero
  have hg_zero : Tendsto (fun t => (S t).G / (S t).N) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (hIoc.mono hg0) (hIoc.mono fun t ht => (rate_parts (S t) (hG t ht)).1) hrlim
  have hgs : gs = 0 := tendsto_nhds_unique hglim hg_zero
  have hvs2 : vs ^ 2 = 5 * √2 := by
    rw [hgs] at hw
    linarith
  have hvs : vs = √(5 * √2) := by
    rw [← hvs2, Real.sqrt_sq hvs0]
  have hell : Tendsto (fun t => (S t).ell) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_of_sq
    have h2 : Tendsto (fun t => (S t).ell ^ 2 / 2) (𝓝[>] 0) (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun t => by positivity)
        (hIoc.mono fun t ht => (rate_parts (S t) (hG t ht)).2.1) hrlim
    have h3 := h2.const_mul 2
    rw [mul_zero] at h3
    exact h3.congr fun t => by ring
  have hW : Tendsto (fun t => (S t).field.x ^ 2 + (S t).field.y ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun t => ((S t).field.x ^ 2 + (S t).field.y ^ 2) / (2 * (S t).N ^ 2))
        (𝓝[>] 0) (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun t => by positivity)
        (hIoc.mono fun t ht => (rate_parts (S t) (hG t ht)).2.2) hrlim
    have h3 := h2.mul ((hNlim.pow 2).const_mul 2)
    rw [zero_mul] at h3
    exact h3.congr fun t =>
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (pow_ne_zero 2 (S t).N_pos.ne'))
  have hfx : Tendsto (fun t => (S t).field.x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_of_sq (squeeze_zero (fun t => sq_nonneg _)
      (fun t => le_add_of_nonneg_right (sq_nonneg _)) hW)
  have hfy : Tendsto (fun t => (S t).field.y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_of_sq (squeeze_zero (fun t => sq_nonneg _)
      (fun t => le_add_of_nonneg_left (sq_nonneg _)) hW)
  -- the velocities
  have ha : Tendsto (fun t => (S t).a) (𝓝[>] 0) (𝓝 (√(5 * √2))) := by
    have h1 : Tendsto (fun t => (S t).v - ((S t).x * (S t).field.x + (S t).y * (S t).field.y)
        / (S t).N) (𝓝[>] 0) (𝓝 (vs - (0 * 0 + 0 * 0) / 1)) :=
      hvlim.sub (((hx.mul hfx).add (hy.mul hfy)).div hNlim one_ne_zero)
    have e : vs - (0 * 0 + 0 * 0) / 1 = √(5 * √2) := by rw [hvs]; ring
    rw [e] at h1
    exact h1.congr fun t => (a_eq (S t)).symm
  have hb' : Tendsto (fun t => (S t).b) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t => (S t).ell - ((S t).x * (S t).field.y - (S t).y * (S t).field.x)
        / (S t).N) (𝓝[>] 0) (𝓝 (0 - (0 * 0 - 0 * 0) / 1)) :=
      hell.sub (((hx.mul hfy).sub (hy.mul hfx)).div hNlim one_ne_zero)
    have e : (0 : ℝ) - (0 * 0 - 0 * 0) / 1 = 0 := by ring
    rw [e] at h1
    exact h1.congr fun t => (b_eq (S t)).symm
  have hc' : Tendsto (fun t => (S t).c) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t => (S t).field.x + ((S t).x * (S t).a - (S t).y * (S t).b))
        (𝓝[>] 0) (𝓝 (0 + (0 * √(5 * √2) - 0 * 0))) :=
      hfx.add ((hx.mul ha).sub (hy.mul hb'))
    have e : (0 : ℝ) + (0 * √(5 * √2) - 0 * 0) = 0 := by ring
    rw [e] at h1
    exact h1.congr fun t => (c_eq (S t)).symm
  have hd' : Tendsto (fun t => (S t).d) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t => (S t).field.y + ((S t).x * (S t).b + (S t).y * (S t).a))
        (𝓝[>] 0) (𝓝 (0 + (0 * 0 + 0 * √(5 * √2)))) :=
      hfy.add ((hx.mul hb').add (hy.mul ha))
    have e : (0 : ℝ) + (0 * 0 + 0 * √(5 * √2)) = 0 := by ring
    rw [e] at h1
    exact h1.congr fun t => (d_eq (S t)).symm
  exact ⟨hx, hy, ha, hb', hc', hd'⟩

/-! ## The shape of an ejection with the middle body at the centre -/

variable {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt}

/-- The shape of an ejection whose limiting configuration has body `1` at the origin and bodies
`0`, `2` distinct tends to `ζ = 0`. -/
lemma tendsto_shape_middle {G : ℝ} {m : Fin 3 → ℝ} (h : IsEjection G m q p L b)
    (hL1 : L 1 = 0) (hL02 : L 0 ≠ L 2) :
    Tendsto (fun t => (jacobiZ₂ q t / jacobiZ₁ q t).re) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => (jacobiZ₂ q t / jacobiZ₁ q t).im) (𝓝[>] 0) (𝓝 0) := by
  have hc : ∀ i, Tendsto (fun t => (((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t i)) (𝓝[>] 0)
      (𝓝 (toC (L i))) := by
    intro i
    have h1 := (toCL.continuous.tendsto (L i)).comp (h.shape i)
    refine h1.congr fun t => ?_
    show toC ((configSize (q t))⁻¹ • q t i) = _
    rw [map_smul, Complex.real_smul]
  have h1 : Tendsto (fun t => (b0 : ℂ) * ((((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t 2)
      - (((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t 0))) (𝓝[>] 0)
      (𝓝 ((b0 : ℂ) * (toC (L 2) - toC (L 0)))) :=
    ((hc 2).sub (hc 0)).const_mul _
  have h2 : Tendsto (fun t => (a0 : ℂ) * ((((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t 1)))
      (𝓝[>] 0) (𝓝 ((a0 : ℂ) * toC (L 1))) := (hc 1).const_mul _
  rw [hL1, map_zero, mul_zero] at h2
  have hne : (b0 : ℂ) * (toC (L 2) - toC (L 0)) ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast b0_pos.ne') ?_
    intro h0
    exact hL02 (toC_injective (sub_eq_zero.mp h0)).symm
  have h3 := h2.div h1 hne
  rw [zero_div] at h3
  have h4 : Tendsto (fun t => jacobiZ₂ q t / jacobiZ₁ q t) (𝓝[>] 0) (𝓝 0) := by
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos := configSize_pos (h.collisionFree t ht 0 1 (by decide))
    have hcne : (((configSize (q t))⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (inv_pos.mpr hpos).ne'
    show (a0 : ℂ) * ((((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t 1))
        / ((b0 : ℂ) * ((((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t 2)
          - (((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t 0)))
      = (a0 : ℂ) * toC (q t 1) / ((b0 : ℂ) * (toC (q t 2) - toC (q t 0)))
    rw [show (a0 : ℂ) * ((((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t 1))
        = (((configSize (q t))⁻¹ : ℝ) : ℂ) * ((a0 : ℂ) * toC (q t 1)) by ring,
      show (b0 : ℂ) * ((((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t 2)
          - (((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t 0))
        = (((configSize (q t))⁻¹ : ℝ) : ℂ) * ((b0 : ℂ) * (toC (q t 2) - toC (q t 0))) by ring,
      mul_div_mul_left _ _ hcne]
  constructor
  · have h5 := (Complex.continuous_re.tendsto _).comp h4
    rw [Complex.zero_re] at h5
    exact h5
  · have h5 := (Complex.continuous_im.tendsto _).comp h4
    rw [Complex.zero_im] at h5
    exact h5

/-! ## (E1) Convergence of the reduced state to `Eplus` -/

/-- **(E1), with the energy hypothesis.** Let `q, p` be a hyperbolic ejection of three unit masses
(`G = 1`), total outgoing momentum zero, nonnegative energy relation along the motion, with a
limiting configuration that has body `1` at the origin and bodies `0`, `2` distinct. Then its
reduced state tends to `Eplus` as `t → 0⁺`. -/
theorem ejection_tendsto_Eplus (h : IsEjection 1 (fun _ => 1) q p L b) (hL1 : L 1 = 0)
    (hL02 : L 0 ≠ L 2) (hb : ∑ i, b i = 0)
    (hG : ∀ t > 0,
      0 ≤ (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).G) :
    TendstoState (fun t => toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t))
      (𝓝[>] 0) Eplus := by
  have hN : ∀ t ∈ Ioi (0 : ℝ), NewtonAt q p t := fun t ht => h.newtonAt hb ht
  obtain ⟨θ, y, ρ, -, -, hθd, -, -, -, -⟩ :=
    exists_reduced_time_on isOpen_Ioi (convex_Ioi 0) (mem_Ioi.mpr one_pos) hN
  have hθlim := h.tendsto_reducedTime hb hG hθd
  obtain ⟨hx, hy⟩ := tendsto_shape_middle h hL1 hL02
  exact tendsto_Eplus_of_flow (k := fun t => (bigR (jacobiZ₁ q t) (jacobiZ₂ q t))⁻¹) (θ := θ)
    one_pos (fun t ht => flowAt_of_newtonAt (hN t ht.1))
    (fun t ht => inv_pos.mpr (bigR_pos _ (hN t ht.1).Z₁_ne_zero))
    (fun t ht => hθd t ht.1) hθlim (fun t ht => hG t ht.1)
    (fun t ht => h.v_nonneg hb hG ht.1) hx hy

/-- **(E1).** The same with pairwise distinct outgoing velocities instead of the energy
hypothesis. -/
theorem ejection_tendsto_Eplus_of_distinct (h : IsEjection 1 (fun _ => 1) q p L b)
    (hL1 : L 1 = 0) (hL02 : L 0 ≠ L 2) (hb : ∑ i, b i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j) :
    TendstoState (fun t => toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t))
      (𝓝[>] 0) Eplus :=
  ejection_tendsto_Eplus h hL1 hL02 hb fun _ ht => h.G_nonneg hb hdist ht

/-- **(E1) for a rotation of `euler0`.** An ejection of three unit masses with limiting
configuration `rot ψ euler0`, total outgoing momentum zero and pairwise distinct outgoing
velocities has reduced state tending to `Eplus` as `t → 0⁺`, in components and as a vector. -/
theorem euler_ejection_tendsto_Eplus {ψ : ℝ}
    (h : IsEjection 1 (fun _ => 1) q p (fun i => rot ψ (euler0 i)) b) (hb : ∑ i, b i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j) :
    TendstoState (fun t => toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t))
      (𝓝[>] 0) Eplus ∧
    Tendsto (fun t => (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t)
      (jacobiZ₂ p t)).toVec) (𝓝[>] 0) (𝓝 Eplus.toVec) := by
  have h1 := ejection_tendsto_Eplus_of_distinct h (rot_euler0_one ψ) (rot_euler0_ne ψ) hb hdist
  exact ⟨h1, OrbitsInBalls.tendsto_toVec h1⟩

/-! ## (E2) The reduced orbit is a backward orbit at `Eplus` -/

/-- **(E2), general middle configuration.** Let `(q, p)` be an ejection as in
`ejection_tendsto_Eplus_of_distinct`. In the rescaled time `θ` of the ejection (`θ 1 = 0`,
`θ' = 1/R`, `θ → -∞` at the collision) let `y` be its reduced orbit and `r` its size. Then `y`
solves the reduced equations, `y (θ t) → Eplus` as `t → 0⁺`, and for every `ρ > 0` there is a
time `s₁ > 0` such that `τ ↦ y (τ + θ s₁)` is a backward orbit of the adapted fields at `Eplus`
in the closed ball of radius `ρ`. -/
theorem ejection_backwardOrbit_Eplus (h : IsEjection 1 (fun _ => 1) q p L b) (hL1 : L 1 = 0)
    (hL02 : L 0 ≠ L 2) (hb : ∑ i, b i = 0) (hdist : ∀ i j, i ≠ j → b i ≠ b j)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (θ : ℝ → ℝ) (y : ℝ → Fin 6 → ℝ) (r : ℝ → ℝ) (s₁ : ℝ), 0 < s₁ ∧
      StrictMonoOn θ (Ioi 0) ∧ θ 1 = 0 ∧ Tendsto θ (𝓝[>] 0) atBot ∧
      (∀ t, 0 < t → HasDerivAt θ (bigR (jacobiZ₁ q t) (jacobiZ₂ q t))⁻¹ t) ∧
      (∀ t, 0 < t → y (θ t)
        = (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).toVec) ∧
      (∀ t, 0 < t → r (θ t) = size (jacobiZ₁ q t) (jacobiZ₂ q t)) ∧
      (∀ t, 0 < t → HasDerivAt r ((State.ofVec (y (θ t))).v * r (θ t)) (θ t)) ∧
      (∀ t, 0 < t → HasDerivAt y (fieldVec (y (θ t))) (θ t)) ∧
      (∀ τ ≤ θ 1, HasDerivAt y (fieldVec (y τ)) τ) ∧
      Tendsto (fun t => y (θ t)) (𝓝[>] 0) (𝓝 Eplus.toVec) ∧
      Cone.BackwardOrbit (adaptedU fieldVec Eplus.toVec EulerFrame.frame)
        (adaptedS fieldVec Eplus.toVec EulerFrame.frame)
        (Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ)
        (fun τ => (EulerFrame.frame (y (τ + θ s₁) - Eplus.toVec)).1)
        (fun τ => (EulerFrame.frame (y (τ + θ s₁) - Eplus.toVec)).2) 0 := by
  have hN : ∀ t ∈ Ioi (0 : ℝ), NewtonAt q p t := fun t ht => h.newtonAt hb ht
  obtain ⟨θ, y, r, hmono, hθ1, hθd, hy, hr, hyd, hrd⟩ :=
    exists_reduced_time_on isOpen_Ioi (convex_Ioi 0) (mem_Ioi.mpr (one_pos : (0 : ℝ) < 1)) hN
  have hG := fun t (ht : t > 0) => h.G_nonneg hb hdist ht
  have hbot : Tendsto θ (𝓝[>] 0) atBot := h.tendsto_reducedTime hb hG hθd
  have hθc : ContinuousOn θ (Ioi 0) := fun t ht => (hθd t ht).continuousAt.continuousWithinAt
  have hlim : Tendsto (fun t => y (θ t)) (𝓝[>] 0) (𝓝 Eplus.toVec) := by
    refine (OrbitsInBalls.tendsto_toVec
      (ejection_tendsto_Eplus_of_distinct h hL1 hL02 hb hdist)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hy t ht]
  have hyd' : ∀ s, 0 < s → HasDerivAt y (fieldVec (y (θ s))) (θ s) := fun s hs => hyd s hs
  have hyτ : ∀ τ ≤ θ 1, HasDerivAt y (fieldVec (y τ)) τ := by
    intro τ hτ
    obtain ⟨t, ht, htτ⟩ := EjectionOrbitReduced.exists_time_eq hθc hbot one_pos hτ
    have h1 := hyd t ht.1
    rw [htτ] at h1
    exact h1
  obtain ⟨s₁, hs₁, ho⟩ := EjectionOrbitReduced.ejection_backwardOrbit hθc hbot hyd' hlim hρ
  exact ⟨θ, y, r, s₁, hs₁, hmono, hθ1, hbot, hθd, hy, hr, hrd, hyd', hyτ, hlim, ho⟩

/-- **(E2) for a rotation of `euler0`.** For an ejection of three unit masses with limiting
configuration `rot ψ euler0`, total outgoing momentum zero and pairwise distinct outgoing
velocities, the conclusion of `ejection_backwardOrbit_Eplus` holds. -/
theorem euler_ejection_backwardOrbit {ψ : ℝ}
    (h : IsEjection 1 (fun _ => 1) q p (fun i => rot ψ (euler0 i)) b) (hb : ∑ i, b i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (θ : ℝ → ℝ) (y : ℝ → Fin 6 → ℝ) (r : ℝ → ℝ) (s₁ : ℝ), 0 < s₁ ∧
      StrictMonoOn θ (Ioi 0) ∧ θ 1 = 0 ∧ Tendsto θ (𝓝[>] 0) atBot ∧
      (∀ t, 0 < t → HasDerivAt θ (bigR (jacobiZ₁ q t) (jacobiZ₂ q t))⁻¹ t) ∧
      (∀ t, 0 < t → y (θ t)
        = (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).toVec) ∧
      (∀ t, 0 < t → r (θ t) = size (jacobiZ₁ q t) (jacobiZ₂ q t)) ∧
      (∀ t, 0 < t → HasDerivAt r ((State.ofVec (y (θ t))).v * r (θ t)) (θ t)) ∧
      (∀ t, 0 < t → HasDerivAt y (fieldVec (y (θ t))) (θ t)) ∧
      (∀ τ ≤ θ 1, HasDerivAt y (fieldVec (y τ)) τ) ∧
      Tendsto (fun t => y (θ t)) (𝓝[>] 0) (𝓝 Eplus.toVec) ∧
      Cone.BackwardOrbit (adaptedU fieldVec Eplus.toVec EulerFrame.frame)
        (adaptedS fieldVec Eplus.toVec EulerFrame.frame)
        (Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ)
        (fun τ => (EulerFrame.frame (y (τ + θ s₁) - Eplus.toVec)).1)
        (fun τ => (EulerFrame.frame (y (τ + θ s₁) - Eplus.toVec)).2) 0 :=
  ejection_backwardOrbit_Eplus h (rot_euler0_one ψ) (rot_euler0_ne ψ) hb hdist hρ

end

end CollinearScattering.EulerEjection
