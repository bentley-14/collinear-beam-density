import CollinearScattering.ReducedLocal
import CollinearScattering.TimeReversal
import CollinearScattering.Conservation

/-!
# Ejections with Lagrange limiting shape tend to the Lagrange ejection point

Let `q, p` be a hyperbolic ejection of three unit masses from triple collision (`IsEjection` of
`DensityStatement.lean`, gravitational constant `1`), with total outgoing momentum zero and with
limiting configuration `lagrange0`. This file proves that its reduced state

  `S t = toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)`

tends to the Lagrange ejection rest point `Lplus` of the blown-up equations as `t → 0⁺`
(`ejection_tendsto_Lplus`), under the hypothesis that the energy relation `G` is nonnegative
along the motion (`G = N r h` with `h` the energy, so this says `h ≥ 0`).

Steps, each a separate statement:

* `IsEjection.newtonAt` (D1): the centre of mass is at the origin, so Newton's equations hold in
  the sense of `ReducedLocal.lean` at every positive time.
* `IsEjection.v_monotoneOn`, `IsEjection.v_nonneg` (D2): the radial velocity `v` of the reduced
  state does not decrease in `t` and is nonnegative.
* `IsEjection.tendsto_reducedTime` (D3): every time `θ` with `θ' = 1/R`, `R = r^(3/2)`, tends to
  `-∞` as `t → 0⁺`.
* `LagrangeEjection.tendsto_Lplus_of_flow`: a curve of states on `(0, T]` that moves along the
  reduced field with speed factor `k = θ'`, `θ → -∞`, with `G ≥ 0`, `v ≥ 0` and shape tending to
  `ζ = -i`, tends to `Lplus`.
* `ejection_tendsto_Lplus` (D4): the conclusion for an ejection.
* `IsEjection.G_nonneg`, `ejection_tendsto_Lplus_of_distinct` (D5): when the outgoing velocities
  are pairwise distinct the hypothesis `G ≥ 0` holds, by conservation of energy (the energy
  `(G/N)/r` is constant, it is at least minus the potential, and the potential tends to zero at
  `+∞`), so the conclusion holds without it.

The argument for the fourth item. In the rescaled time the radial velocity has derivative

  `v' = G/N + ℓ²/2 + |ζ'|²/(2N²) = 2 G/N + √N U(ζ) - v²/2`

(`LagrangeEjection.rate_eq`; the second form is Lagrange's identity together with the energy
relation). Both `v` and `G/N` are monotone and bounded below, so they have limits at `0⁺`, and
`√N U(ζ) → 3` at the Lagrange shape. Hence `v'` has a limit. A positive limit would drive `v` to
`-∞` backward in the rescaled time, so the limit is `0`. The three nonnegative terms of the first
form then tend to `0` separately: `G/N → 0`, `ℓ → 0`, `ζ' → 0`. The second form gives
`v² → 6`, so `v → √6`, and `ζ' = β₂ - ζ β₁ → 0`, `v`, `ℓ` determine the limits of `β₁`, `β₂`.
-/

namespace CollinearScattering

open Set Filter Topology Reduced

noncomputable section

namespace LagrangeEjection

/-! ## Real analysis near `0⁺` -/

/-- A function with zero derivative at every positive time is constant on the positive
half-line. -/
lemma eq_of_hasDerivAt_zero_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ t, 0 < t → HasDerivAt f 0 t) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    f s = f t := by
  have key : ∀ a c : ℝ, 0 < a → a ≤ c → f c = f a := by
    intro a c ha hac
    have hc : ContinuousOn f (Icc a c) :=
      fun x hx => (hf x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
    exact constant_of_has_deriv_right_zero hc
      (fun x hx => (hf x (lt_of_lt_of_le ha hx.1)).hasDerivWithinAt) c (right_mem_Icc.mpr hac)
  rcases le_total s t with h | h
  · exact (key s t hs h).symm
  · exact key t s ht h

/-- A function that is nondecreasing and bounded below on `(0, T]` has a limit at `0⁺`. -/
lemma exists_tendsto_of_monotoneOn {f : ℝ → ℝ} {T m : ℝ} (hT : 0 < T)
    (hmono : MonotoneOn f (Ioc 0 T)) (hm : ∀ t ∈ Ioc 0 T, m ≤ f t) :
    ∃ l, Tendsto f (𝓝[>] 0) (𝓝 l) ∧ m ≤ l ∧ ∀ t ∈ Ioc 0 T, l ≤ f t := by
  have hne : (f '' Ioc 0 T).Nonempty := ⟨f T, T, ⟨hT, le_rfl⟩, rfl⟩
  have hbdd : BddBelow (f '' Ioc 0 T) := ⟨m, by rintro _ ⟨t, ht, rfl⟩; exact hm t ht⟩
  refine ⟨sInf (f '' Ioc 0 T), ?_, le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact hm t ht),
    fun t ht => csInf_le hbdd ⟨t, ht, rfl⟩⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun c hc => ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT hT] with t ht
    exact lt_of_lt_of_le ha (csInf_le hbdd ⟨t, ht, rfl⟩)
  · obtain ⟨_, ⟨s, hs, rfl⟩, hsc⟩ := exists_lt_of_csInf_lt hne hc
    filter_upwards [Ioc_mem_nhdsGT hs.1] with t ht
    exact lt_of_le_of_lt (hmono ⟨ht.1, ht.2.trans hs.2⟩ hs ht.2) hsc

/-- Let `F' = k f` on `(0, T]`, where `k > 0` is the derivative of a time `θ` that tends to `-∞`
at `0⁺`. If `F` is bounded below and `f` has a limit at `0⁺`, the limit is not positive. -/
lemma limit_nonpos_of_bddBelow {F f k θ : ℝ → ℝ} {T m w : ℝ} (hT : 0 < T)
    (hk : ∀ t ∈ Ioc 0 T, 0 < k t)
    (hθ : ∀ t ∈ Ioc 0 T, HasDerivAt θ (k t) t) (hθlim : Tendsto θ (𝓝[>] 0) atBot)
    (hF : ∀ t ∈ Ioc 0 T, HasDerivAt F (k t * f t) t) (hm : ∀ t ∈ Ioc 0 T, m ≤ F t)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 w)) : w ≤ 0 := by
  by_contra hw
  push_neg at hw
  have hev : {t | w / 2 < f t} ∈ 𝓝[>] (0 : ℝ) := hf.eventually (lt_mem_nhds (half_lt_self hw))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  obtain ⟨T', hT', hT'T, hT'u⟩ : ∃ T', 0 < T' ∧ T' ≤ T ∧ T' ≤ u :=
    ⟨min T u, lt_min hT hu, min_le_left _ _, min_le_right _ _⟩
  have hin : ∀ t ∈ Ioc 0 T', t ∈ Ioc 0 T := fun t ht => ⟨ht.1, ht.2.trans hT'T⟩
  have hfl : ∀ t ∈ Ioc 0 T', w / 2 < f t := fun t ht => hsub ⟨ht.1, ht.2.trans hT'u⟩
  have hd : ∀ t ∈ Ioc 0 T', HasDerivAt (fun s => F s - w / 2 * θ s)
      (k t * f t - w / 2 * k t) t := fun t ht =>
    (hF t (hin t ht)).sub ((hθ t (hin t ht)).const_mul (w / 2))
  have hmono : MonotoneOn (fun s => F s - w / 2 * θ s) (Ioc 0 T') := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 T')
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hd t ht').deriv]
      have h1 := mul_pos (hk t (hin t ht')) (sub_pos.mpr (hfl t ht'))
      linarith
  have hbound : ∀ t ∈ Ioc 0 T', (m - F T' + w / 2 * θ T') / (w / 2) ≤ θ t := by
    intro t ht
    have h1 : F t - w / 2 * θ t ≤ F T' - w / 2 * θ T' := hmono ht ⟨hT', le_rfl⟩ ht.2
    have h2 := hm t (hin t ht)
    rw [div_le_iff₀ (half_pos hw)]
    linarith
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), θ t < (m - F T' + w / 2 * θ T') / (w / 2) :=
    hθlim.eventually (eventually_lt_atBot _)
  obtain ⟨t, ht1, ht2⟩ := (h3.and (Ioc_mem_nhdsGT hT')).exists
  exact absurd (hbound t ht2) (not_le.mpr ht1)

/-- A function whose square tends to zero tends to zero. -/
lemma tendsto_zero_of_sq {u : ℝ → ℝ} {l : Filter ℝ} (h : Tendsto (fun t => u t ^ 2) l (𝓝 0)) :
    Tendsto u l (𝓝 0) := by
  have h1 := h.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h1
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr h1

/-! ## Algebra of the reduced field -/

/-- The derivative of the radial velocity in the rescaled time, in the form
`2 G/N + √N U - v²/2` with `U = b0 + P^(-1/2) + M^(-1/2)`. -/
def rate (s : State) : ℝ := 2 * (s.G / s.N) + s.rN * (b0 + s.iP + s.iM) - s.v ^ 2 / 2

/-- Lagrange's identity `(|β₁|² + |β₂|²) N = N² (v² + ℓ²) + |ζ'|²` combined with the energy
relation. -/
lemma field_sq_identity (s : State) :
    (s.field.x ^ 2 + s.field.y ^ 2) / (2 * s.N ^ 2)
      = s.G / s.N + s.rN * (b0 + s.iP + s.iM) - s.v ^ 2 / 2 - s.ell ^ 2 / 2 := by
  have hN0 : s.N ≠ 0 := s.N_pos.ne'
  simp only [State.G, State.ell, State.v, State.field]
  field_simp
  simp only [State.N]
  ring

lemma rate_eq (s : State) :
    rate s = s.G / s.N + s.ell ^ 2 / 2 + (s.field.x ^ 2 + s.field.y ^ 2) / (2 * s.N ^ 2) := by
  rw [field_sq_identity, rate]
  ring

/-- With `G ≥ 0` each of the three terms of `v'` lies between `0` and `v'`. -/
lemma rate_parts (s : State) (hG : 0 ≤ s.G) :
    s.G / s.N ≤ rate s ∧ s.ell ^ 2 / 2 ≤ rate s ∧
      (s.field.x ^ 2 + s.field.y ^ 2) / (2 * s.N ^ 2) ≤ rate s := by
  have hN := s.N_pos
  have h1 : 0 ≤ s.G / s.N := div_nonneg hG hN.le
  have h2 : 0 ≤ s.ell ^ 2 / 2 := by positivity
  have h3 : 0 ≤ (s.field.x ^ 2 + s.field.y ^ 2) / (2 * s.N ^ 2) := by positivity
  rw [rate_eq]
  exact ⟨by linarith, by linarith, by linarith⟩

lemma rate_nonneg (s : State) (hG : 0 ≤ s.G) : 0 ≤ rate s :=
  le_trans (div_nonneg hG s.N_pos.le) (rate_parts s hG).1

/-- `β₁` from `v`, `ℓ` and `ζ' = β₂ - ζ β₁`: real part. -/
lemma a_eq (s : State) : s.a = s.v - (s.x * s.field.x + s.y * s.field.y) / s.N := by
  have hN0 : s.N ≠ 0 := s.N_pos.ne'
  simp only [State.v, State.field]
  field_simp
  simp only [State.N]
  ring

/-- `β₁` from `v`, `ℓ` and `ζ'`: imaginary part. -/
lemma b_eq (s : State) : s.b = s.ell - (s.x * s.field.y - s.y * s.field.x) / s.N := by
  have hN0 : s.N ≠ 0 := s.N_pos.ne'
  simp only [State.ell, State.field]
  field_simp
  simp only [State.N]
  ring

lemma c_eq (s : State) : s.c = s.field.x + (s.x * s.a - s.y * s.b) := by
  simp only [State.field]
  ring

lemma d_eq (s : State) : s.d = s.field.y + (s.x * s.b + s.y * s.a) := by
  simp only [State.field]
  ring

/-- The Lagrange ejection point in coordinates. -/
lemma Lplus_eq : Lplus = ⟨0, -1, √6, 0, 0, -√6⟩ := by
  simp [Lplus, Lminus, State.rev]

/-! ## A curve of states that moves along the reduced field -/

/-- At the time `t` the curve of states `S` is regular and moves along the reduced field with
speed factor `k` (for a solution of Newton's equations, `k = 1/R`). -/
structure FlowAt (S : ℝ → State) (k t : ℝ) : Prop where
  reg : (S t).Regular
  hx : HasDerivAt (fun u => (S u).x) (k * (S t).field.x) t
  hy : HasDerivAt (fun u => (S u).y) (k * (S t).field.y) t
  ha : HasDerivAt (fun u => (S u).a) (k * (S t).field.a) t
  hb : HasDerivAt (fun u => (S u).b) (k * (S t).field.b) t
  hc : HasDerivAt (fun u => (S u).c) (k * (S t).field.c) t
  hd : HasDerivAt (fun u => (S u).d) (k * (S t).field.d) t

variable {S : ℝ → State} {k t : ℝ}

/-- The law of the radial velocity along a curve that moves along the field. -/
lemma FlowAt.hasDerivAt_v (h : FlowAt S k t) :
    HasDerivAt (fun u => (S u).v) (k * rate (S t)) t := by
  have h1 := hasDerivAt_v_of_components h.hx h.hy h.ha h.hc h.hd
  refine h1.congr_deriv ?_
  have e : (S t).vdot (k * (S t).field.x) (k * (S t).field.y) (k * (S t).field.a)
      (k * (S t).field.c) (k * (S t).field.d)
      = k * (S t).vdot (S t).field.x (S t).field.y (S t).field.a (S t).field.c (S t).field.d := by
    simp only [State.vdot]
    ring
  rw [e, State.vdot_field _ h.reg.1 h.reg.2, rate_eq]

/-- The law of `G/N` (the size times the energy): `(G/N)' = v G/N` in the rescaled time. -/
lemma FlowAt.hasDerivAt_g (h : FlowAt S k t) :
    HasDerivAt (fun u => (S u).G / (S u).N) (k * ((S t).v * ((S t).G / (S t).N))) t := by
  have hN0 : (S t).N ≠ 0 := (S t).N_pos.ne'
  have hG := hasDerivAt_G_of_components h.hx h.hy h.ha h.hb h.hc h.hd h.reg.1 h.reg.2
  have hN := hasDerivAt_N_of_components h.hx h.hy
  have e1 : (S t).Gdot (k * (S t).field.x) (k * (S t).field.y) (k * (S t).field.a)
      (k * (S t).field.b) (k * (S t).field.c) (k * (S t).field.d)
      = k * ((3 * (S t).v - 2 * (S t).a) * (S t).G) := by
    rw [← State.Gdot_field _ h.reg.1 h.reg.2]
    simp only [State.Gdot]
    ring
  have e2 : 2 * (S t).x * (k * (S t).field.x) + 2 * (S t).y * (k * (S t).field.y)
      = k * (2 * (S t).N * ((S t).v - (S t).a)) := by
    rw [← (S t).N_field]
    ring
  rw [e1] at hG
  rw [e2] at hN
  refine (hG.div hN hN0).congr_deriv ?_
  field_simp
  ring

/-- **Convergence to the Lagrange ejection point, for a curve of states.** Let `S` move along the
reduced field on `(0, T]` with positive speed factor `k`, the derivative of a time `θ` that tends
to `-∞` at `0⁺`. Assume `G ≥ 0` and `v ≥ 0` along `S`, and that the shape `ζ` tends to `-i`.
Then `S` tends to `Lplus`. -/
theorem tendsto_Lplus_of_flow {S : ℝ → State} {k θ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hflow : ∀ t ∈ Ioc 0 T, FlowAt S (k t) t) (hk : ∀ t ∈ Ioc 0 T, 0 < k t)
    (hθ : ∀ t ∈ Ioc 0 T, HasDerivAt θ (k t) t) (hθlim : Tendsto θ (𝓝[>] 0) atBot)
    (hG : ∀ t ∈ Ioc 0 T, 0 ≤ (S t).G) (hv : ∀ t ∈ Ioc 0 T, 0 ≤ (S t).v)
    (hx : Tendsto (fun t => (S t).x) (𝓝[>] 0) (𝓝 0))
    (hy : Tendsto (fun t => (S t).y) (𝓝[>] 0) (𝓝 (-1))) :
    TendstoState S (𝓝[>] 0) Lplus := by
  have hIoc : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 T := Ioc_mem_nhdsGT hT
  -- the functions of the shape have the limits of the Lagrange point
  have hshape : TendstoState
      (fun t => (⟨(S t).x, (S t).y, Lminus.a, Lminus.b, Lminus.c, Lminus.d⟩ : State))
      (𝓝[>] 0) Lminus :=
    ⟨hx, hy, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
  have hNlim : Tendsto (fun t => (S t).N) (𝓝[>] 0) (𝓝 2) := by
    have h1 := hshape.tendsto_N
    rw [Lminus_N] at h1
    exact h1
  have hQlim : Tendsto (fun t => (S t).rN * (b0 + (S t).iP + (S t).iM)) (𝓝[>] 0) (𝓝 3) := by
    have h1 := hshape.tendsto_rN.mul
      (((hshape.tendsto_iP Lminus_regular.1).const_add b0).add
        (hshape.tendsto_iM Lminus_regular.2))
    have e : Lminus.rN * (b0 + Lminus.iP + Lminus.iM) = 3 := by
      rw [Lminus_rN, Lminus_iP, Lminus_iM, b0_eq]
      linear_combination (3 / 2 : ℝ) * sqrt_two_sq
    rw [e] at h1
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
  have hrlim : Tendsto (fun t => rate (S t)) (𝓝[>] 0) (𝓝 (2 * gs + 3 - vs ^ 2 / 2)) :=
    ((hglim.const_mul 2).add hQlim).sub ((hvlim.pow 2).div_const 2)
  have hw_le : 2 * gs + 3 - vs ^ 2 / 2 ≤ 0 :=
    limit_nonpos_of_bddBelow (F := fun u => (S u).v) (f := fun t => rate (S t)) hT hk hθ hθlim
      hvd hv hrlim
  have hr0 : ∀ t ∈ Ioc 0 T, 0 ≤ rate (S t) := fun t ht => rate_nonneg (S t) (hG t ht)
  have hw_ge : 0 ≤ 2 * gs + 3 - vs ^ 2 / 2 := ge_of_tendsto hrlim (hIoc.mono hr0)
  have hw : 2 * gs + 3 - vs ^ 2 / 2 = 0 := le_antisymm hw_le hw_ge
  rw [hw] at hrlim
  -- the three terms tend to zero
  have hg_zero : Tendsto (fun t => (S t).G / (S t).N) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (hIoc.mono hg0) (hIoc.mono fun t ht => (rate_parts (S t) (hG t ht)).1) hrlim
  have hgs : gs = 0 := tendsto_nhds_unique hglim hg_zero
  have hvs2 : vs ^ 2 = 6 := by
    rw [hgs] at hw
    linarith
  have hvs : vs = √6 := by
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
  have ha : Tendsto (fun t => (S t).a) (𝓝[>] 0) (𝓝 √6) := by
    have h1 : Tendsto (fun t => (S t).v - ((S t).x * (S t).field.x + (S t).y * (S t).field.y)
        / (S t).N) (𝓝[>] 0) (𝓝 (vs - (0 * 0 + -1 * 0) / 2)) :=
      hvlim.sub (((hx.mul hfx).add (hy.mul hfy)).div hNlim two_ne_zero)
    have e : vs - (0 * 0 + -1 * 0) / 2 = √6 := by rw [hvs]; ring
    rw [e] at h1
    exact h1.congr fun t => (a_eq (S t)).symm
  have hb' : Tendsto (fun t => (S t).b) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t => (S t).ell - ((S t).x * (S t).field.y - (S t).y * (S t).field.x)
        / (S t).N) (𝓝[>] 0) (𝓝 (0 - (0 * 0 - -1 * 0) / 2)) :=
      hell.sub (((hx.mul hfy).sub (hy.mul hfx)).div hNlim two_ne_zero)
    have e : (0 : ℝ) - (0 * 0 - -1 * 0) / 2 = 0 := by ring
    rw [e] at h1
    exact h1.congr fun t => (b_eq (S t)).symm
  have hc' : Tendsto (fun t => (S t).c) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t => (S t).field.x + ((S t).x * (S t).a - (S t).y * (S t).b))
        (𝓝[>] 0) (𝓝 (0 + (0 * √6 - -1 * 0))) :=
      hfx.add ((hx.mul ha).sub (hy.mul hb'))
    have e : (0 : ℝ) + (0 * √6 - -1 * 0) = 0 := by ring
    rw [e] at h1
    exact h1.congr fun t => (c_eq (S t)).symm
  have hd' : Tendsto (fun t => (S t).d) (𝓝[>] 0) (𝓝 (-√6)) := by
    have h1 : Tendsto (fun t => (S t).field.y + ((S t).x * (S t).b + (S t).y * (S t).a))
        (𝓝[>] 0) (𝓝 (0 + (0 * 0 + -1 * √6))) :=
      hfy.add ((hx.mul hb').add (hy.mul ha))
    have e : (0 : ℝ) + (0 * 0 + -1 * √6) = -√6 := by ring
    rw [e] at h1
    exact h1.congr fun t => (d_eq (S t)).symm
  rw [Lplus_eq]
  exact ⟨hx, hy, ha, hb', hc', hd'⟩

/-! ## The reduced state of a solution of Newton's equations -/

variable {q p : ℝ → Fin 3 → Pt}

/-- The accelerations of three unit masses sum to zero. -/
lemma sum_accel_unit (x : Fin 3 → Pt) : ∑ i, accel 1 (fun _ => 1) x i = 0 := by
  refine ext_inner_left ℝ fun c => ?_
  rw [inner_sum, inner_zero_right]
  have h := sum_inner_accel_eq_zero (G := 1) (m := fun _ : Fin 3 => (1 : ℝ)) c x
  simpa using h

/-- Without collision the reduced state is regular. -/
lemma regular_of_newtonAt {t : ℝ} (h : NewtonAt q p t) :
    (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).Regular := by
  have h0 := h.Z₁_ne_zero
  refine ⟨?_, ?_⟩
  · have e : (a0 : ℂ) * (jacobiZ₂ q t / jacobiZ₁ q t) + b0
        = ((a0 : ℂ) * jacobiZ₂ q t + b0 * jacobiZ₁ q t) / jacobiZ₁ q t := by
      rw [add_div, mul_div_assoc, mul_div_assoc, div_self h0, mul_one]
    rw [State.P_eq, toState_ζ, e]
    exact Complex.normSq_pos.mpr (div_ne_zero h.A_ne_zero h0)
  · have e : (a0 : ℂ) * (jacobiZ₂ q t / jacobiZ₁ q t) - b0
        = ((a0 : ℂ) * jacobiZ₂ q t - b0 * jacobiZ₁ q t) / jacobiZ₁ q t := by
      rw [sub_div, mul_div_assoc, mul_div_assoc, div_self h0, mul_one]
    rw [State.M_eq, toState_ζ, e]
    exact Complex.normSq_pos.mpr (div_ne_zero h.B_ne_zero h0)

/-- The reduced state of a solution of Newton's equations moves along the reduced field with
speed factor `1/R`. -/
lemma flowAt_of_newtonAt {t : ℝ} (h : NewtonAt q p t) :
    FlowAt (fun u => toState (jacobiZ₁ q u) (jacobiZ₂ q u) (jacobiZ₁ p u) (jacobiZ₂ p u))
      (bigR (jacobiZ₁ q t) (jacobiZ₂ q t))⁻¹ t := by
  have hred := hasDerivAt_pi.mp h.reduced
  exact ⟨regular_of_newtonAt h, hred 0, hred 1, hred 2, hred 3, hred 4, hred 5⟩

/-- The size of a pair of Jacobi vectors that tend to zero tends to zero. -/
lemma tendsto_size_zero {Z₁ Z₂ : ℝ → ℂ} {l : Filter ℝ} (h1 : Tendsto Z₁ l (𝓝 0))
    (h2 : Tendsto Z₂ l (𝓝 0)) : Tendsto (fun t => size (Z₁ t) (Z₂ t)) l (𝓝 0) := by
  have h3 : Tendsto (fun t => Complex.normSq (Z₁ t) + Complex.normSq (Z₂ t)) l
      (𝓝 (Complex.normSq 0 + Complex.normSq 0)) :=
    ((Complex.continuous_normSq.tendsto 0).comp h1).add
      ((Complex.continuous_normSq.tendsto 0).comp h2)
  have h4 := h3.sqrt
  rw [map_zero, add_zero, Real.sqrt_zero] at h4
  exact h4

lemma tendsto_bigR_zero {Z₁ Z₂ : ℝ → ℂ} {l : Filter ℝ} (h1 : Tendsto Z₁ l (𝓝 0))
    (h2 : Tendsto Z₂ l (𝓝 0)) : Tendsto (fun t => bigR (Z₁ t) (Z₂ t)) l (𝓝 0) := by
  have hs := tendsto_size_zero h1 h2
  have h3 := hs.mul hs.sqrt
  rw [Real.sqrt_zero, mul_zero] at h3
  exact h3

/-- A configuration with two distinct bodies has positive size. -/
lemma configSize_pos {x : Fin 3 → Pt} (h : x 0 ≠ x 1) : 0 < configSize x := by
  unfold configSize
  apply Real.sqrt_pos.mpr
  rw [Fin.sum_univ_three]
  by_contra hle
  push_neg at hle
  have h0 : ‖x 0‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖]
  have h1 : ‖x 1‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖]
  have h0' : x 0 = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0)
  have h1' : x 1 = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)
  exact h (h0'.trans h1'.symm)

lemma toC_lagrange0_zero : toC (lagrange0 0) = ⟨-(1 / 2), 1 / (2 * √3)⟩ := rfl
lemma toC_lagrange0_one : toC (lagrange0 1) = ⟨0, -(1 / √3)⟩ := rfl
lemma toC_lagrange0_two : toC (lagrange0 2) = ⟨1 / 2, 1 / (2 * √3)⟩ := rfl

lemma a0_eq_sqrt_three_mul : a0 = √3 * b0 := by
  unfold a0 b0
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- A curve in the plane whose velocity tends to a nonzero vector goes to infinity. -/
lemma tendsto_norm_atTop_of_tendsto_deriv {d d' : ℝ → Pt} {w : Pt}
    (hd : ∀ t, 0 < t → HasDerivAt d (d' t) t) (hlim : Tendsto d' atTop (𝓝 w)) (hw : w ≠ 0) :
    Tendsto (fun t => ‖d t‖) atTop atTop := by
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  obtain ⟨c, hc⟩ : ∃ c, c = ‖w‖ ^ 2 / 2 := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  have hin : Tendsto (fun t => (inner ℝ (d' t) w : ℝ)) atTop (𝓝 (inner ℝ w w : ℝ)) :=
    hlim.inner tendsto_const_nhds
  have hlt : c < (inner ℝ w w : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hc]
    linarith [pow_pos hwpos 2]
  have hev : ∀ᶠ t in atTop, c < (inner ℝ (d' t) w : ℝ) := hin.eventually (lt_mem_nhds hlt)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hev.and (eventually_gt_atTop 0))
  have hφd : ∀ t ∈ Ici T₀, HasDerivAt (fun u => (inner ℝ (d u) w : ℝ) - c * u)
      ((inner ℝ (d' t) w : ℝ) - c) t := by
    intro t ht
    have h1 : HasDerivAt (fun u => (inner ℝ (d u) w : ℝ))
        ((inner ℝ (d t) (0 : Pt) : ℝ) + inner ℝ (d' t) w) t :=
      (hd t (hT₀ t ht).2).inner ℝ (hasDerivAt_const t w)
    rw [inner_zero_right, zero_add] at h1
    have h2 := h1.sub ((hasDerivAt_id' t).const_mul c)
    rw [mul_one] at h2
    exact h2
  have hmono : MonotoneOn (fun u => (inner ℝ (d u) w : ℝ) - c * u) (Ici T₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici T₀)
    · exact fun t ht => (hφd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hφd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hφd t ht').deriv]
      linarith [(hT₀ t ht').1]
  have hlow : ∀ t ∈ Ici T₀, ((inner ℝ (d T₀) w : ℝ) - c * T₀ + c * t) / ‖w‖ ≤ ‖d t‖ := by
    intro t ht
    have h1 : (inner ℝ (d T₀) w : ℝ) - c * T₀ ≤ (inner ℝ (d t) w : ℝ) - c * t :=
      hmono Set.self_mem_Ici ht ht
    have h2 := real_inner_le_norm (d t) w
    rw [div_le_iff₀ hwpos]
    linarith
  have hct : Tendsto (fun t : ℝ => c * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hcpos tendsto_id
  have hadd : Tendsto (fun t : ℝ => ((inner ℝ (d T₀) w : ℝ) - c * T₀) + c * t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ hct
  have hdiv : Tendsto (fun t : ℝ => ((inner ℝ (d T₀) w : ℝ) - c * T₀ + c * t) / ‖w‖)
      atTop atTop := hadd.atTop_div_const hwpos
  have hle : ∀ᶠ t in atTop, ((inner ℝ (d T₀) w : ℝ) - c * T₀ + c * t) / ‖w‖ ≤ ‖d t‖ := by
    filter_upwards [eventually_ge_atTop T₀] with t ht using hlow t ht
  exact tendsto_atTop_mono' atTop hle hdiv

end LagrangeEjection

open LagrangeEjection

variable {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt}

/-! ## D1: Newton's equations with centre of mass at the origin -/

/-- **Newton's equations along an ejection.** For an ejection of three unit masses with
gravitational constant `1` and total outgoing momentum zero, the centre of mass is at the origin
at every positive time, so `NewtonAt` holds there. -/
theorem IsEjection.newtonAt (h : IsEjection 1 (fun _ => 1) q p L b) (hb : ∑ i, b i = 0)
    {t : ℝ} (ht : 0 < t) : NewtonAt q p t := by
  -- the total momentum is constant, and it tends to zero at `+∞`
  have hPd : ∀ s, 0 < s → HasDerivAt (fun u => ∑ i, p u i) 0 s := by
    intro s hs
    have h1 := HasDerivAt.sum (u := Finset.univ) (A := fun i u => p u i)
      (A' := fun i => accel 1 (fun _ => 1) (q s) i) (fun i _ => h.newton s hs i)
    rwa [sum_accel_unit] at h1
  have hP : ∀ s, 0 < s → ∑ i, p s i = 0 := by
    intro s hs
    have h1 : Tendsto (fun u => ∑ i, p u i) atTop (𝓝 (∑ i, b i)) :=
      tendsto_finsetSum _ fun i _ => h.outgoing i
    have h2 : Tendsto (fun u => ∑ i, p u i) atTop (𝓝 (∑ i, p s i)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact eq_of_hasDerivAt_zero_pos hPd hs hu
    rw [← hb]
    exact tendsto_nhds_unique h2 h1
  -- the centre of mass is constant, and it tends to zero at `0⁺`
  have hQd : ∀ s, 0 < s → HasDerivAt (fun u => ∑ i, q u i) 0 s := by
    intro s hs
    have h1 := HasDerivAt.sum (u := Finset.univ) (A := fun i u => q u i)
      (A' := fun i => p s i) (fun i _ => h.velocity s hs i)
    rwa [hP s hs] at h1
  have hQ : ∑ i, q t i = 0 := by
    have h1 : Tendsto (fun u => ∑ i, q u i) (𝓝[>] 0) (𝓝 (∑ _i : Fin 3, (0 : Pt))) :=
      tendsto_finsetSum _ fun i _ => h.collision i
    have h2 : Tendsto (fun u => ∑ i, q u i) (𝓝[>] 0) (𝓝 (∑ i, q t i)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact eq_of_hasDerivAt_zero_pos hQd ht hu
    have h3 := tendsto_nhds_unique h2 h1
    rw [Finset.sum_const_zero] at h3
    exact h3
  rw [Fin.sum_univ_three] at hQ
  exact ⟨h.collisionFree t ht, h.velocity t ht, h.newton t ht, hQ⟩

/-- The Jacobi vectors of an ejection tend to zero at the collision. -/
lemma IsEjection.tendsto_jacobi_zero {G : ℝ} {m : Fin 3 → ℝ} (h : IsEjection G m q p L b) :
    Tendsto (jacobiZ₁ q) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (jacobiZ₂ q) (𝓝[>] 0) (𝓝 0) := by
  have hc : ∀ i, Tendsto (fun t => toC (q t i)) (𝓝[>] 0) (𝓝 0) := by
    intro i
    have h1 := (toCL.continuous.tendsto 0).comp (h.collision i)
    rw [map_zero] at h1
    exact h1
  constructor
  · have h1 : Tendsto (fun t => (b0 : ℂ) * (toC (q t 2) - toC (q t 0))) (𝓝[>] 0)
        (𝓝 ((b0 : ℂ) * (0 - 0))) := ((hc 2).sub (hc 0)).const_mul _
    rw [sub_zero, mul_zero] at h1
    exact h1
  · have h1 : Tendsto (fun t => (a0 : ℂ) * toC (q t 1)) (𝓝[>] 0) (𝓝 ((a0 : ℂ) * 0)) :=
      (hc 1).const_mul _
    rw [mul_zero] at h1
    exact h1

/-! ## D2: the radial velocity is monotone and nonnegative -/

/-- **The radial velocity does not decrease along an ejection of nonnegative energy.** -/
theorem IsEjection.v_monotoneOn (h : IsEjection 1 (fun _ => 1) q p L b) (hb : ∑ i, b i = 0)
    (hG : ∀ t > 0,
      0 ≤ (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).G) :
    MonotoneOn
      (fun t => (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).v)
      (Ioi 0) := by
  have hd : ∀ t, 0 < t → HasDerivAt
      (fun u => (toState (jacobiZ₁ q u) (jacobiZ₂ q u) (jacobiZ₁ p u) (jacobiZ₂ p u)).v)
      ((bigR (jacobiZ₁ q t) (jacobiZ₂ q t))⁻¹
        * rate (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t))) t :=
    fun t ht => (flowAt_of_newtonAt (h.newtonAt hb ht)).hasDerivAt_v
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : 0 < t := interior_subset ht
    rw [(hd t ht').deriv]
    exact mul_nonneg (inv_nonneg.mpr (bigR_pos _ (h.newtonAt hb ht').Z₁_ne_zero).le)
      (rate_nonneg _ (hG t ht'))

/-- **The radial velocity is nonnegative along an ejection of nonnegative energy.** Otherwise the
size would be bounded below near the collision. -/
theorem IsEjection.v_nonneg (h : IsEjection 1 (fun _ => 1) q p L b) (hb : ∑ i, b i = 0)
    (hG : ∀ t > 0,
      0 ≤ (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).G)
    {t : ℝ} (ht : 0 < t) :
    0 ≤ (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).v := by
  by_contra hneg
  push_neg at hneg
  have hN : ∀ s, 0 < s → NewtonAt q p s := fun s hs => h.newtonAt hb hs
  have hmono := h.v_monotoneOn hb hG
  have hsd : ∀ s ∈ Ioc 0 t, HasDerivAt (fun u => size (jacobiZ₁ q u) (jacobiZ₂ q u))
      ((toState (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s)).v
        * size (jacobiZ₁ q s) (jacobiZ₂ q s) / bigR (jacobiZ₁ q s) (jacobiZ₂ q s)) s :=
    fun s hs => hasDerivAt_size' (hN s hs.1).hasDerivAt_Z₁ (hN s hs.1).hasDerivAt_Z₂
      (hN s hs.1).Z₁_ne_zero
  have hanti : AntitoneOn (fun u => size (jacobiZ₁ q u) (jacobiZ₂ q u)) (Ioc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 t)
    · exact fun s hs => (hsd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hsd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hsd s hs').deriv]
      have h0 := (hN s hs'.1).Z₁_ne_zero
      have hv : (toState (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s)).v
          ≤ (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).v :=
        hmono (mem_Ioi.mpr hs'.1) (mem_Ioi.mpr ht) hs'.2
      have h1 := size_pos (jacobiZ₂ q s) h0
      have h2 := bigR_pos (jacobiZ₂ q s) h0
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) h1.le) h2.le
  have hlim := tendsto_size_zero h.tendsto_jacobi_zero.1 h.tendsto_jacobi_zero.2
  have hpos := size_pos (jacobiZ₂ q t) (hN t ht).Z₁_ne_zero
  have hge : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      size (jacobiZ₁ q t) (jacobiZ₂ q t) ≤ size (jacobiZ₁ q s) (jacobiZ₂ q s) := by
    filter_upwards [Ioc_mem_nhdsGT ht] with s hs
    exact hanti hs ⟨ht, le_rfl⟩ hs.2
  have hle := ge_of_tendsto hlim hge
  linarith

/-! ## D3: the rescaled time tends to `-∞` at the collision -/

/-- **The rescaled time of an ejection of nonnegative energy is unbounded below.** Every `θ`
with `θ' = 1/R` on the positive half-line (for instance the one of `exists_reduced_time_on` on
`Ioi 0`) tends to `-∞` as `t → 0⁺`. -/
theorem IsEjection.tendsto_reducedTime (h : IsEjection 1 (fun _ => 1) q p L b)
    (hb : ∑ i, b i = 0)
    (hG : ∀ t > 0,
      0 ≤ (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).G)
    {θ : ℝ → ℝ}
    (hθ : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt θ (bigR (jacobiZ₁ q t) (jacobiZ₂ q t))⁻¹ t) :
    Tendsto θ (𝓝[>] 0) atBot := by
  have hN : ∀ s, 0 < s → NewtonAt q p s := fun s hs => h.newtonAt hb hs
  have hmono := h.v_monotoneOn hb hG
  obtain ⟨C, hC⟩ : ∃ C, C = 3 / 2
      * (toState (jacobiZ₁ q 1) (jacobiZ₂ q 1) (jacobiZ₁ p 1) (jacobiZ₂ p 1)).v + 1 := ⟨_, rfl⟩
  have hCpos : 0 < C := by
    have := h.v_nonneg hb hG one_pos
    linarith
  have hRd : ∀ s, 0 < s → HasDerivAt (fun u => bigR (jacobiZ₁ q u) (jacobiZ₂ q u))
      (3 / 2 * (toState (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s)).v) s :=
    fun s hs => hasDerivAt_bigR (hN s hs).hasDerivAt_Z₁ (hN s hs).hasDerivAt_Z₂
      (hN s hs).Z₁_ne_zero
  have hRlim : Tendsto (fun u => bigR (jacobiZ₁ q u) (jacobiZ₂ q u)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_bigR_zero h.tendsto_jacobi_zero.1 h.tendsto_jacobi_zero.2
  -- `R ≤ C t` on `(0, 1]`
  have hd1 : ∀ s ∈ Ioc (0 : ℝ) 1,
      HasDerivAt (fun u => C * u - bigR (jacobiZ₁ q u) (jacobiZ₂ q u))
        (C - 3 / 2
          * (toState (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s)).v) s :=
    fun s hs => (((hasDerivAt_id' s).const_mul C).sub (hRd s hs.1)).congr_deriv (by ring)
  have hmono1 : MonotoneOn (fun u => C * u - bigR (jacobiZ₁ q u) (jacobiZ₂ q u)) (Ioc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
    · exact fun s hs => (hd1 s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd1 s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hd1 s hs').deriv]
      have hv : (toState (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s)).v
          ≤ (toState (jacobiZ₁ q 1) (jacobiZ₂ q 1) (jacobiZ₁ p 1) (jacobiZ₂ p 1)).v :=
        hmono (mem_Ioi.mpr hs'.1) (mem_Ioi.mpr one_pos) hs'.2
      linarith
  have hRle : ∀ s ∈ Ioc (0 : ℝ) 1, bigR (jacobiZ₁ q s) (jacobiZ₂ q s) ≤ C * s := by
    intro s hs
    have hl : Tendsto (fun u => C * u - bigR (jacobiZ₁ q u) (jacobiZ₂ q u)) (𝓝[>] 0)
        (𝓝 (C * 0 - 0)) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul C).sub hRlim
    have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), C * u - bigR (jacobiZ₁ q u) (jacobiZ₂ q u)
        ≤ C * s - bigR (jacobiZ₁ q s) (jacobiZ₂ q s) := by
      filter_upwards [Ioc_mem_nhdsGT hs.1] with u hu
      exact hmono1 ⟨hu.1, hu.2.trans hs.2⟩ hs hu.2
    have h1 := le_of_tendsto hl hev
    linarith
  -- `θ - log / C` does not decrease on `(0, 1]`
  have hd2 : ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun u => θ u - C⁻¹ * Real.log u)
      ((bigR (jacobiZ₁ q s) (jacobiZ₂ q s))⁻¹ - C⁻¹ * s⁻¹) s :=
    fun s hs => (hθ s (mem_Ioi.mpr hs.1)).sub ((Real.hasDerivAt_log hs.1.ne').const_mul C⁻¹)
  have hmono2 : MonotoneOn (fun u => θ u - C⁻¹ * Real.log u) (Ioc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
    · exact fun s hs => (hd2 s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd2 s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hd2 s hs').deriv]
      have hR := bigR_pos (jacobiZ₂ q s) (hN s hs'.1).Z₁_ne_zero
      have h1 : (C * s)⁻¹ ≤ (bigR (jacobiZ₁ q s) (jacobiZ₂ q s))⁻¹ := inv_anti₀ hR (hRle s hs')
      rw [mul_inv] at h1
      linarith
  have hup : ∀ s ∈ Ioc (0 : ℝ) 1, θ s ≤ θ 1 + C⁻¹ * Real.log s := by
    intro s hs
    have h1 : θ s - C⁻¹ * Real.log s ≤ θ 1 - C⁻¹ * Real.log 1 :=
      hmono2 hs ⟨one_pos, le_rfl⟩ hs.2
    rw [Real.log_one, mul_zero, sub_zero] at h1
    linarith
  have hlog : Tendsto (fun s => θ 1 + C⁻¹ * Real.log s) (𝓝[>] 0) atBot :=
    tendsto_atBot_add_const_left _ _
      (Real.tendsto_log_nhdsGT_zero.const_mul_atBot (inv_pos.mpr hCpos))
  refine tendsto_atBot_mono' _ ?_ hlog
  filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs using hup s hs

/-! ## D4: convergence to the Lagrange ejection point -/

/-- The shape of an ejection with limiting configuration `lagrange0` tends to `ζ = -i`. -/
lemma IsEjection.tendsto_shape_lagrange0 {G : ℝ} {m : Fin 3 → ℝ}
    (h : IsEjection G m q p lagrange0 b) :
    Tendsto (fun t => (jacobiZ₂ q t / jacobiZ₁ q t).re) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => (jacobiZ₂ q t / jacobiZ₁ q t).im) (𝓝[>] 0) (𝓝 (-1)) := by
  have hc : ∀ i, Tendsto (fun t => (((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t i)) (𝓝[>] 0)
      (𝓝 (toC (lagrange0 i))) := by
    intro i
    have h1 := (toCL.continuous.tendsto (lagrange0 i)).comp (h.shape i)
    refine h1.congr fun t => ?_
    show toC ((configSize (q t))⁻¹ • q t i) = _
    rw [map_smul, Complex.real_smul]
  have h1 : Tendsto (fun t => (b0 : ℂ) * ((((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t 2)
      - (((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t 0))) (𝓝[>] 0)
      (𝓝 ((b0 : ℂ) * (toC (lagrange0 2) - toC (lagrange0 0)))) :=
    ((hc 2).sub (hc 0)).const_mul _
  have h2 : Tendsto (fun t => (a0 : ℂ) * ((((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t 1)))
      (𝓝[>] 0) (𝓝 ((a0 : ℂ) * toC (lagrange0 1))) := (hc 1).const_mul _
  have e1 : (b0 : ℂ) * (toC (lagrange0 2) - toC (lagrange0 0)) = (b0 : ℂ) := by
    have e : toC (lagrange0 2) - toC (lagrange0 0) = 1 := by
      rw [toC_lagrange0_two, toC_lagrange0_zero]
      apply Complex.ext
      · norm_num
      · norm_num
    rw [e, mul_one]
  have e2 : (a0 : ℂ) * toC (lagrange0 1) = ((-b0 : ℝ) : ℂ) * Complex.I := by
    have h3 : √3 * (1 / √3) = 1 := mul_one_div_cancel (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [toC_lagrange0_one]
    apply Complex.ext
    · simp
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      rw [a0_eq_sqrt_three_mul]
      linear_combination (-b0) * h3
  have hb0 : (b0 : ℂ) ≠ 0 := by exact_mod_cast b0_pos.ne'
  rw [e1] at h1
  rw [e2] at h2
  have h3 := h2.div h1 hb0
  have e3 : ((-b0 : ℝ) : ℂ) * Complex.I / (b0 : ℂ) = -Complex.I := by
    push_cast
    field_simp
  rw [e3] at h3
  have h4 : Tendsto (fun t => jacobiZ₂ q t / jacobiZ₁ q t) (𝓝[>] 0) (𝓝 (-Complex.I)) := by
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
    rw [Complex.neg_re, Complex.I_re, neg_zero] at h5
    exact h5
  · have h5 := (Complex.continuous_im.tendsto _).comp h4
    rw [Complex.neg_im, Complex.I_im] at h5
    exact h5

/-- **An ejection with Lagrange limiting shape tends to the Lagrange ejection point.** Let
`q, p` be a hyperbolic ejection of three unit masses (gravitational constant `1`) from triple
collision with limiting configuration `lagrange0`, total outgoing momentum zero, and nonnegative
energy relation `G` along the motion. Then its reduced state tends to `Lplus` as `t → 0⁺`. -/
theorem ejection_tendsto_Lplus {q p : ℝ → Fin 3 → Pt} {b : Fin 3 → Pt}
    (h : IsEjection 1 (fun _ => 1) q p lagrange0 b) (hb : ∑ i, b i = 0)
    (hG : ∀ t > 0,
      0 ≤ (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).G) :
    TendstoState (fun t => toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t))
      (𝓝[>] 0) Lplus := by
  have hN : ∀ t ∈ Ioi (0 : ℝ), NewtonAt q p t := fun t ht => h.newtonAt hb ht
  obtain ⟨θ, y, ρ, -, -, hθd, -, -, -, -⟩ :=
    exists_reduced_time_on isOpen_Ioi (convex_Ioi 0) (mem_Ioi.mpr one_pos) hN
  have hθlim := h.tendsto_reducedTime hb hG hθd
  obtain ⟨hx, hy⟩ := h.tendsto_shape_lagrange0
  exact tendsto_Lplus_of_flow (k := fun t => (bigR (jacobiZ₁ q t) (jacobiZ₂ q t))⁻¹) (θ := θ)
    one_pos (fun t ht => flowAt_of_newtonAt (hN t ht.1))
    (fun t ht => inv_pos.mpr (bigR_pos _ (hN t ht.1).Z₁_ne_zero))
    (fun t ht => hθd t ht.1) hθlim (fun t ht => hG t ht.1)
    (fun t ht => h.v_nonneg hb hG ht.1) hx hy

/-! ## D5: the energy relation is nonnegative when the outgoing velocities are distinct -/

/-- **The energy relation of an ejection with distinct outgoing velocities is nonnegative.**
The energy `(G/N)/r` is constant along the motion, it is at least minus the potential, and the
potential tends to zero at `+∞` because the bodies separate. -/
theorem IsEjection.G_nonneg (h : IsEjection 1 (fun _ => 1) q p L b) (hb : ∑ i, b i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j) {t : ℝ} (ht : 0 < t) :
    0 ≤ (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).G := by
  have hN : ∀ s, 0 < s → NewtonAt q p s := fun s hs => h.newtonAt hb hs
  -- the energy `(G/N)/r` has zero derivative
  have hEd : ∀ s, 0 < s → HasDerivAt
      (fun u => (toState (jacobiZ₁ q u) (jacobiZ₂ q u) (jacobiZ₁ p u) (jacobiZ₂ p u)).G
        / (toState (jacobiZ₁ q u) (jacobiZ₂ q u) (jacobiZ₁ p u) (jacobiZ₂ p u)).N
        / size (jacobiZ₁ q u) (jacobiZ₂ q u)) 0 s := by
    intro s hs
    have h0 := (hN s hs).Z₁_ne_zero
    have hg := (flowAt_of_newtonAt (hN s hs)).hasDerivAt_g
    have hs' := hasDerivAt_size' (hN s hs).hasDerivAt_Z₁ (hN s hs).hasDerivAt_Z₂ h0
    refine (hg.div hs' (size_pos (jacobiZ₂ q s) h0).ne').congr_deriv ?_
    ring
  -- it is the energy of the Jacobi form
  have hE : ∀ s, 0 < s →
      (toState (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s)).G
        / (toState (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s)).N
        / size (jacobiZ₁ q s) (jacobiZ₂ q s)
      = energy (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s) := by
    intro s hs
    have h0 := (hN s hs).Z₁_ne_zero
    rw [toState_G (V₁ := jacobiZ₁ p s) (V₂ := jacobiZ₂ p s) h0 (hN s hs).A_ne_zero
      (hN s hs).B_ne_zero, mul_assoc,
      mul_div_cancel_left₀ _ (State.N_pos _).ne',
      mul_div_cancel_left₀ _ (size_pos (jacobiZ₂ q s) h0).ne']
  -- the energy is at least minus the potential
  have hlow : ∀ s, 0 < s →
      -(‖q s 2 - q s 0‖⁻¹ + ‖q s 1 - q s 0‖⁻¹ + ‖q s 1 - q s 2‖⁻¹)
        ≤ energy (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s) := by
    intro s hs
    have hA : ‖(a0 : ℂ) * jacobiZ₂ q s + b0 * jacobiZ₁ q s‖ = ‖q s 1 - q s 0‖ := by
      rw [(hN s hs).jacobi_A, ← map_sub toC, abs_toC]
    have hB : ‖(a0 : ℂ) * jacobiZ₂ q s - b0 * jacobiZ₁ q s‖ = ‖q s 1 - q s 2‖ := by
      rw [(hN s hs).jacobi_B, ← map_sub toC, abs_toC]
    have hZ : ‖jacobiZ₁ q s‖ = b0 * ‖q s 2 - q s 0‖ := by
      unfold jacobiZ₁
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg b0_pos.le, ← map_sub toC, abs_toC]
    have h1 : 0 ≤ Complex.normSq (jacobiZ₁ p s) + Complex.normSq (jacobiZ₂ p s) :=
      add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    have h2 : b0 / (b0 * ‖q s 2 - q s 0‖) = ‖q s 2 - q s 0‖⁻¹ := by
      rw [div_mul_eq_div_div, div_self b0_pos.ne', one_div]
    unfold energy
    rw [hA, hB, hZ, h2, one_div, one_div]
    linarith
  -- the potential tends to zero at `+∞`
  have hsep : ∀ i j, i ≠ j → Tendsto (fun s => ‖q s i - q s j‖⁻¹) atTop (𝓝 0) := by
    intro i j hij
    have h1 := tendsto_norm_atTop_of_tendsto_deriv (d := fun s => q s i - q s j)
      (d' := fun s => p s i - p s j) (w := b i - b j)
      (fun s hs => (h.velocity s hs i).sub (h.velocity s hs j))
      ((h.outgoing i).sub (h.outgoing j)) (sub_ne_zero.mpr (hdist i j hij))
    exact tendsto_inv_atTop_zero.comp h1
  have hU : Tendsto (fun s => -(‖q s 2 - q s 0‖⁻¹ + ‖q s 1 - q s 0‖⁻¹ + ‖q s 1 - q s 2‖⁻¹))
      atTop (𝓝 0) := by
    have h1 := (((hsep 2 0 (by decide)).add (hsep 1 0 (by decide))).add
      (hsep 1 2 (by decide))).neg
    rw [add_zero, add_zero, neg_zero] at h1
    exact h1
  -- so the energy is nonnegative
  have hE0 : 0 ≤ energy (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t) := by
    refine le_of_tendsto hU ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hts : (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).G
          / (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).N
          / size (jacobiZ₁ q t) (jacobiZ₂ q t)
        = (toState (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s)).G
          / (toState (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s)).N
          / size (jacobiZ₁ q s) (jacobiZ₂ q s) := eq_of_hasDerivAt_zero_pos hEd ht hs
    rw [← hE t ht, hts, hE s hs]
    exact hlow s hs
  have h0 := (hN t ht).Z₁_ne_zero
  rw [toState_G (V₁ := jacobiZ₁ p t) (V₂ := jacobiZ₂ p t) h0 (hN t ht).A_ne_zero
    (hN t ht).B_ne_zero]
  exact mul_nonneg (mul_nonneg (State.N_pos _).le (size_pos (jacobiZ₂ q t) h0).le) hE0

/-- **An ejection with Lagrange limiting shape and distinct outgoing velocities tends to the
Lagrange ejection point.** The hypothesis on the energy relation in `ejection_tendsto_Lplus`
follows from conservation of energy. -/
theorem ejection_tendsto_Lplus_of_distinct {q p : ℝ → Fin 3 → Pt} {b : Fin 3 → Pt}
    (h : IsEjection 1 (fun _ => 1) q p lagrange0 b) (hb : ∑ i, b i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j) :
    TendstoState (fun t => toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t))
      (𝓝[>] 0) Lplus :=
  ejection_tendsto_Lplus h hb fun _ ht => h.G_nonneg hb hdist ht

end

end CollinearScattering
