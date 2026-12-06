import CollinearScattering.ReducedShadow
import CollinearScattering.PassageRotation

/-!
# The rotation along the reduced shadowing orbit

* (R1) `fbL`, `fbE`: the coordinate `b` of the reduced state as a linear function of the adapted
  coordinates in the boxes at `Lminus` and `Eplus` (both rest points have `b = 0`).
* (R2) `euler_backward_b_zero`: the unstable manifold of `Eplus` is collinear; along every
  backward orbit in the box at `Eplus` the coordinate `b` vanishes. Proof by the reflection
  `(x, y, a, b, c, d) ↦ (x, -y, a, -b, c, -d)` (complex conjugation of `ζ, β₁, β₂`), which
  commutes with the field, fixes `Eplus` and acts on the adapted coordinates by changing the
  signs of the stable coordinates `0, 1, 2`, and uniqueness of backward orbits on the graph.
* (R3) `connecting_tails`: the two tails of the angle integral along the connecting orbit.
* (R4) `rotation_estimate`: the angle integral along a shadow orbit is within
  `C (|μ| + (1 + σ) e^{-cσ} + (1 + τ) e^{-cτ})` of `IS(sL) + Δ`.
-/

namespace CollinearScattering.RotationLimit

open Set Filter Topology Metric MeasureTheory
open CollinearScattering.Reduced CollinearScattering.ConnectingData CollinearScattering.PassageBVP
open CollinearScattering.PassageData CollinearScattering.TransitDefect
open CollinearScattering.PassageRotation

noncomputable section

/-! ## (R1) The coordinate `b` in the two boxes -/

lemma Lminus_toVec_3 : Lminus.toVec 3 = 0 := by simp [State.toVec, Lminus]

lemma Eplus_toVec_3 : Eplus.toVec 3 = 0 := by simp [State.toVec, Eplus]

/-- The coordinate `b` of the state with adapted coordinates `z` at `Lminus`. -/
def fbL (z : LagrangeFrame.E3 × LagrangeFrame.E3) : ℝ := LagrangeFrame.frame.symm z 3

/-- The coordinate `b` of the state with adapted coordinates `z` at `Eplus`. -/
def fbE (z : EulerFrame.E2 × EulerFrame.E4) : ℝ := EulerFrame.frame.symm z 3

lemma fbL_eq (z : LagrangeFrame.E3 × LagrangeFrame.E3) :
    (Lminus.toVec + LagrangeFrame.frame.symm z) 3 = fbL z := by
  rw [Pi.add_apply, Lminus_toVec_3, zero_add]; rfl

lemma fbE_eq (z : EulerFrame.E2 × EulerFrame.E4) :
    (Eplus.toVec + EulerFrame.frame.symm z) 3 = fbE z := by
  rw [Pi.add_apply, Eplus_toVec_3, zero_add]; rfl

lemma fbE_eq_snd (z : EulerFrame.E2 × EulerFrame.E4) : fbE z = z.2 2 := by
  rw [← fbE_eq]; exact ptE_3 z

lemma fbL_zero : fbL 0 = 0 := by simp [fbL]

lemma fbE_zero : fbE 0 = 0 := by simp [fbE]

/-- The norm of the inverse frame at `Lminus`. -/
abbrev NL : ℝ := ‖(LagrangeFrame.frame.symm :
  LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))‖

/-- The norm of the inverse frame at `Eplus`. -/
abbrev NE : ℝ := ‖(EulerFrame.frame.symm : EulerFrame.E2 × EulerFrame.E4 →L[ℝ] (Fin 6 → ℝ))‖

lemma fbL_lip (z w : LagrangeFrame.E3 × LagrangeFrame.E3) : |fbL z - fbL w| ≤ NL * ‖z - w‖ := by
  have e : fbL z - fbL w = LagrangeFrame.frame.symm (z - w) 3 := by
    simp only [fbL, map_sub, Pi.sub_apply]
  rw [e, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ 3).trans (ContinuousLinearMap.le_opNorm
    (LagrangeFrame.frame.symm : LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ)) _)

lemma fbE_lip (z w : EulerFrame.E2 × EulerFrame.E4) : |fbE z - fbE w| ≤ NE * ‖z - w‖ := by
  have e : fbE z - fbE w = EulerFrame.frame.symm (z - w) 3 := by
    simp only [fbE, map_sub, Pi.sub_apply]
  rw [e, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ 3).trans (ContinuousLinearMap.le_opNorm
    (EulerFrame.frame.symm : EulerFrame.E2 × EulerFrame.E4 →L[ℝ] (Fin 6 → ℝ)) _)

lemma NL_nonneg : 0 ≤ NL := norm_nonneg _
lemma NE_nonneg : 0 ≤ NE := norm_nonneg _

/-! ## (R2) The unstable manifold of `Eplus` is collinear -/

/-- Complex conjugation of `ζ, β₁, β₂`. -/
def cjS (s : State) : State := ⟨s.x, -s.y, s.a, -s.b, s.c, -s.d⟩

section cj

variable (s : State)

lemma cj_N : (cjS s).N = s.N := by simp [State.N, cjS]
lemma cj_P : (cjS s).P = s.P := by simp only [State.P, cjS]; ring
lemma cj_M : (cjS s).M = s.M := by simp only [State.M, cjS]; ring
lemma cj_iP : (cjS s).iP = s.iP := by simp only [State.iP, cj_P]
lemma cj_iM : (cjS s).iM = s.iM := by simp only [State.iM, cj_M]
lemma cj_rN : (cjS s).rN = s.rN := by simp only [State.rN, cj_N]
lemma cj_v : (cjS s).v = s.v := by simp only [State.v, cj_N]; simp only [cjS]; ring

/-- The field commutes with complex conjugation. -/
theorem field_cj : (cjS s).field = cjS s.field := by
  ext
  · simp only [State.field, cjS]; ring
  · simp only [State.field, cjS]; ring
  · simp only [State.field, cj_N, cj_rN, cj_v, State.F1r, cj_iP, cj_iM]; simp only [cjS]; ring
  · simp only [State.field, cj_N, cj_rN, cj_v, State.F1i, cj_iP, cj_iM]; simp only [cjS]; ring
  · simp only [State.field, cj_N, cj_rN, cj_v, State.F2r, cj_iP, cj_iM]; simp only [cjS]; ring
  · simp only [State.field, cj_N, cj_rN, cj_v, State.F2i, cj_iP, cj_iM]; simp only [cjS]; ring

end cj

/-- Conjugation on `ℝ⁶`. -/
def cjV (w : Fin 6 → ℝ) : Fin 6 → ℝ := ![w 0, -w 1, w 2, -w 3, w 4, -w 5]

lemma fieldVec_cjV (w : Fin 6 → ℝ) : fieldVec (cjV w) = cjV (fieldVec w) := by
  have h : State.ofVec (cjV w) = cjS (State.ofVec w) := rfl
  show (State.ofVec (cjV w)).field.toVec = cjV ((State.ofVec w).field.toVec)
  rw [h, field_cj]
  rfl

/-- The sign change of the stable coordinates `0, 1, 2` at `Eplus`. -/
def Rs : EulerFrame.E4 →L[ℝ] EulerFrame.E4 :=
  ((EuclideanSpace.equiv (Fin 4) ℝ).symm : (Fin 4 → ℝ) →L[ℝ] EulerFrame.E4).comp
    ((ContinuousLinearMap.pi (![
        (-1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0,
        (-1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1,
        (-1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2,
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3] :
          Fin 4 → ((Fin 4 → ℝ) →L[ℝ] ℝ))).comp
      ((EuclideanSpace.equiv (Fin 4) ℝ) : EulerFrame.E4 →L[ℝ] (Fin 4 → ℝ)))

lemma Rs_0 (y : EulerFrame.E4) : (Rs y) 0 = -1 * y 0 := rfl
lemma Rs_1 (y : EulerFrame.E4) : (Rs y) 1 = -1 * y 1 := rfl
lemma Rs_2 (y : EulerFrame.E4) : (Rs y) 2 = -1 * y 2 := rfl
lemma Rs_3 (y : EulerFrame.E4) : (Rs y) 3 = y 3 := rfl

lemma norm_Rs (y : EulerFrame.E4) : ‖Rs y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_four,
    Rs_0, Rs_1, Rs_2, Rs_3]
  simp only [norm_mul, norm_neg, norm_one, one_mul]

lemma ptE_Rs (u : EulerFrame.E2) (s : EulerFrame.E4) : ptE (u, Rs s) = cjV (ptE (u, s)) := by
  funext i
  fin_cases i
  · show ptE (u, Rs s) 0 = ptE (u, s) 0
    rw [ptE_0, ptE_0]; dsimp only; rw [Rs_3]
  · show ptE (u, Rs s) 1 = -ptE (u, s) 1
    rw [ptE_1, ptE_1]; dsimp only; rw [Rs_0]; ring
  · show ptE (u, Rs s) 2 = ptE (u, s) 2
    rw [ptE_2, ptE_2]
  · show ptE (u, Rs s) 3 = -ptE (u, s) 3
    rw [ptE_3, ptE_3]; dsimp only; rw [Rs_2]; ring
  · show ptE (u, Rs s) 4 = ptE (u, s) 4
    rw [ptE_4, ptE_4]; dsimp only; rw [Rs_3]
  · show ptE (u, Rs s) 5 = -ptE (u, s) 5
    rw [ptE_5, ptE_5]; dsimp only; rw [Rs_0, Rs_1]; ring

lemma frame_cjV (w : Fin 6 → ℝ) :
    EulerFrame.frame (cjV w) = ((EulerFrame.frame w).1, Rs (EulerFrame.frame w).2) := by
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i
    · show (EulerFrame.frame (cjV w)).1 0 = (EulerFrame.frame w).1 0
      rw [EulerFrame.frame_fst, EulerFrame.frame_fst]
      rfl
    · show (EulerFrame.frame (cjV w)).1 1 = (EulerFrame.frame w).1 1
      rw [EulerFrame.frame_fst, EulerFrame.frame_fst]
      rfl
  · ext i
    fin_cases i
    · show (EulerFrame.frame (cjV w)).2 0 = -1 * (EulerFrame.frame w).2 0
      rw [EulerFrame.frame_snd, EulerFrame.frame_snd]
      show -w 1 = -1 * w 1
      ring
    · show (EulerFrame.frame (cjV w)).2 1 = -1 * (EulerFrame.frame w).2 1
      rw [EulerFrame.frame_snd, EulerFrame.frame_snd]
      show (-w 5 - 3 * vE / 4 * -w 1) / RestMargins.omega
        = -1 * ((w 5 - 3 * vE / 4 * w 1) / RestMargins.omega)
      ring
    · show (EulerFrame.frame (cjV w)).2 2 = -1 * (EulerFrame.frame w).2 2
      rw [EulerFrame.frame_snd, EulerFrame.frame_snd]
      show -w 3 = -1 * w 3
      ring
    · show (EulerFrame.frame (cjV w)).2 3 = (EulerFrame.frame w).2 3
      rw [EulerFrame.frame_snd, EulerFrame.frame_snd]
      rfl

lemma adaptedU_Rs (u : EulerFrame.E2) (s : EulerFrame.E4) :
    adaptedU fieldVec Eplus.toVec EulerFrame.frame (u, Rs s) =
      adaptedU fieldVec Eplus.toVec EulerFrame.frame (u, s) := by
  unfold adaptedU
  have h := ptE_Rs u s
  unfold ptE at h
  rw [h, fieldVec_cjV, frame_cjV]

lemma adaptedS_Rs (u : EulerFrame.E2) (s : EulerFrame.E4) :
    adaptedS fieldVec Eplus.toVec EulerFrame.frame (u, Rs s) =
      Rs (adaptedS fieldVec Eplus.toVec EulerFrame.frame (u, s)) := by
  unfold adaptedS
  have h := ptE_Rs u s
  unfold ptE at h
  rw [h, fieldVec_cjV, frame_cjV]

/-- A backward orbit started earlier is a backward orbit. -/
lemma backward_shift {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {gu : X × Y → X} {gs : X × Y → Y}
    {B : Set (X × Y)} {u : ℝ → X} {s : ℝ → Y} (o : Cone.BackwardOrbit gu gs B u s 0)
    {t₀ : ℝ} (ht₀ : t₀ ≤ 0) :
    Cone.BackwardOrbit gu gs B (fun t => u (t + t₀)) (fun t => s (t + t₀)) 0 :=
  ⟨fun t ht => HasDerivAt.comp_add_const t t₀ (o.du (t + t₀) (by linarith)),
    fun t ht => HasDerivAt.comp_add_const t t₀ (o.ds (t + t₀) (by linarith)),
    fun t ht => o.mem (t + t₀) (by linarith)⟩

/-- The reflection of a backward orbit in the box at `Eplus` is a backward orbit. -/
lemma reflect_backward {ρ : ℝ} {u : ℝ → EulerFrame.E2} {s : ℝ → EulerFrame.E4}
    (o : Cone.BackwardOrbit (adaptedU fieldVec Eplus.toVec EulerFrame.frame)
      (adaptedS fieldVec Eplus.toVec EulerFrame.frame)
      (closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ) u s 0) :
    Cone.BackwardOrbit (adaptedU fieldVec Eplus.toVec EulerFrame.frame)
      (adaptedS fieldVec Eplus.toVec EulerFrame.frame)
      (closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ) u (fun t => Rs (s t)) 0 := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · show HasDerivAt u (adaptedU fieldVec Eplus.toVec EulerFrame.frame (u t, Rs (s t))) t
    rw [adaptedU_Rs]; exact o.du t ht
  · show HasDerivAt (fun t => Rs (s t))
      (adaptedS fieldVec Eplus.toVec EulerFrame.frame (u t, Rs (s t))) t
    rw [adaptedS_Rs]
    exact Rs.hasFDerivAt.comp_hasDerivAt t (o.ds t ht)
  · have h := o.mem t ht
    rw [mem_closedBall_zero_iff, Prod.norm_def] at h ⊢
    rwa [norm_Rs]

/-- At time `0`, a backward orbit in the box at `Eplus` has `b = 0`. -/
theorem euler_backward_b_zero0 {a b ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4}
    {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hB : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      a b ℓ L ρ Φ Ψ) {u : ℝ → EulerFrame.E2} {s : ℝ → EulerFrame.E4}
    (o : Cone.BackwardOrbit (adaptedU fieldVec Eplus.toVec EulerFrame.frame)
      (adaptedS fieldVec Eplus.toVec EulerFrame.frame)
      (closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ) u s 0)
    (hu : ‖u 0‖ + ℓ * ρ / a ≤ ρ) : s 0 2 = 0 := by
  have h1 := (hB.Φuniq u s o hu).1
  have h2 := (hB.Φuniq u (fun t => Rs (s t)) (reflect_backward o) hu).1
  have h3 : Rs (s 0) = s 0 := h2.trans h1.symm
  have h4 := congrArg (fun y : EulerFrame.E4 => y 2) h3
  simp only [Rs_2] at h4
  linarith

/-- **(R2) The unstable manifold of `Eplus` is collinear:** along every backward orbit in the box
at `Eplus` with admissible unstable coordinate the coordinate `b = s 2` vanishes. -/
theorem euler_backward_b_zero {a b ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4}
    {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hB : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      a b ℓ L ρ Φ Ψ) {u : ℝ → EulerFrame.E2} {s : ℝ → EulerFrame.E4}
    (o : Cone.BackwardOrbit (adaptedU fieldVec Eplus.toVec EulerFrame.frame)
      (adaptedS fieldVec Eplus.toVec EulerFrame.frame)
      (closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ) u s 0)
    (hu : ‖u 0‖ + ℓ * ρ / a ≤ ρ) : ∀ t ≤ 0, s t 2 = 0 := by
  intro t ht
  have hdec := (hB.Φuniq u s o hu).2.2 t ht
  have hrate : 0 < a - ℓ - ℓ * L := by linarith [hB.hLu2]
  have hexp : Real.exp ((a - ℓ - ℓ * L) * (t - 0)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hut : ‖u t‖ ≤ ‖u 0‖ :=
    hdec.trans (mul_le_of_le_one_right (norm_nonneg _) hexp)
  have h := euler_backward_b_zero0 hB (backward_shift o ht) (by
    show ‖u (0 + t)‖ + ℓ * ρ / a ≤ ρ
    rw [zero_add]; linarith)
  simp only [zero_add] at h
  exact h

/-- **(R2) on the graph:** the unstable graph at `Eplus` has `b`-component zero. -/
theorem euler_graph_b_zero {a b ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4}
    {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hB : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      a b ℓ L ρ Φ Ψ) {x : EulerFrame.E2} (hx : ‖x‖ + ℓ * ρ / a ≤ ρ) : Φ x 2 = 0 := by
  obtain ⟨u, s, o, hu0, hs0⟩ := hB.Φex x hx
  rw [← hs0]
  exact euler_backward_b_zero hB o (by rw [hu0]; exact hx) 0 le_rfl

/-- **(R2) for the integral:** along a backward orbit in the box at `Eplus` (in the form of the
passage theorems), the integral of `b` over `(-∞, 0]` is zero. -/
theorem euler_backward_integral_zero {a b ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4}
    {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hB : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      a b ℓ L ρ Φ Ψ) {u : ℝ → EulerFrame.E2} {s : ℝ → EulerFrame.E4}
    (o : Cone.BackwardOrbit
      (fun z => EulerFrame.A z.1 + (adaptedU fieldVec Eplus.toVec EulerFrame.frame z
        - EulerFrame.A z.1))
      (fun z => EulerFrame.D z.2 + (adaptedS fieldVec Eplus.toVec EulerFrame.frame z
        - EulerFrame.D z.2))
      (closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ) u s 0)
    (hu : ‖u 0‖ + ℓ * ρ / a ≤ ρ) : ∫ t in Iic 0, fbE (u t, s t) = 0 := by
  rw [Perron.field_eq_u, Perron.field_eq_s] at o
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  rw [fbE_eq_snd]
  exact euler_backward_b_zero hB o hu t ht

/-! ## (R3) The tails of the connecting orbit -/

lemma fbL_frame (w : Fin 6 → ℝ) : fbL (LagrangeFrame.frame (w - Lminus.toVec)) = w 3 := by
  rw [← fbL_eq, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]

lemma fbE_frame (w : Fin 6 → ℝ) : fbE (EulerFrame.frame (w - Eplus.toVec)) = w 3 := by
  rw [← fbE_eq, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]

lemma toVec_3 (x : State) : x.toVec 3 = x.b := rfl

/-- **(R3) The two tails of the angle integral along the connecting orbit.** With the past end at
`τL` and the future end at `τE`, the integrals of `b` over `(-∞, τL]` and `(τE, ∞)` (in shifted
form) exist, they are `ψ τL - ψm` and `ψp - ψ τE`, and with the middle part they add up to the
rotation `Δ`. -/
theorem connecting_tails {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hBE : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓE LE ρE ΦE ΨE)
    {τL τE : ℝ} {A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3}
    {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hP : PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
      (√6 / 2) ℓL ρL LL ΦL τL A₀)
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓE ρE LE ΨE τE B₀) :
    IntegrableOn (fun t => (q (t + τL)).b) (Iic 0) ∧
      IntegrableOn (fun t => (q (t + τE)).b) (Ioi 0) ∧
      ∃ ψm ψp : ℝ, Δ = ψp - ψm ∧
        ∫ t in Iic 0, (q (t + τL)).b = ψ τL - ψm ∧
        ∫ t in Ioi 0, (q (t + τE)).b = ψp - ψ τE ∧
        (∫ t in τL..τE, (q t).b) = ψ τE - ψ τL ∧
        (∫ t in Iic 0, (q (t + τL)).b) + (∫ t in τL..τE, (q t).b)
          + (∫ t in Ioi 0, (q (t + τE)).b) = Δ := by
  have oL : Cone.BackwardOrbit
      (fun z => LagrangeFrame.A z.1 + (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame z
        - LagrangeFrame.A z.1))
      (fun z => LagrangeFrame.D z.2 + (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame z
        - LagrangeFrame.D z.2))
      (closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL)
      (fun t => (LagrangeFrame.frame ((q (t + τL)).toVec - Lminus.toVec)).1)
      (fun t => (LagrangeFrame.frame ((q (t + τL)).toVec - Lminus.toVec)).2) 0 := by
    rw [Perron.field_eq_u, Perron.field_eq_s]; exact hP.orbit
  have oE : Cone.ForwardOrbit
      (fun z => EulerFrame.A z.1 + (adaptedU fieldVec Eplus.toVec EulerFrame.frame z
        - EulerFrame.A z.1))
      (fun z => EulerFrame.D z.2 + (adaptedS fieldVec Eplus.toVec EulerFrame.frame z
        - EulerFrame.D z.2))
      (closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE)
      (fun t => (EulerFrame.frame ((q (t + τE)).toVec - Eplus.toVec)).1)
      (fun t => (EulerFrame.frame ((q (t + τE)).toVec - Eplus.toVec)).2) 0 := by
    rw [Perron.field_eq_u, Perron.field_eq_s]; exact hF.orbit
  have iL := (backward_integrable hBL.hyp hBL.gap4 hBL.gapa hBL.gapb oL NL_nonneg
    (fun z _ w _ => fbL_lip z w) fbL_zero).1
  have iE := (forward_integrable hBE.hyp hBE.gap4 hBE.gapa hBE.gapb oE NE_nonneg
    (fun z _ w _ => fbE_lip z w) fbE_zero).1
  have eL : (fun t => fbL ((LagrangeFrame.frame ((q (t + τL)).toVec - Lminus.toVec)).1,
      (LagrangeFrame.frame ((q (t + τL)).toVec - Lminus.toVec)).2)) =
      fun t => (q (t + τL)).b := by
    funext t; rw [Prod.mk.eta, fbL_frame]; rfl
  have eE : (fun t => fbE ((EulerFrame.frame ((q (t + τE)).toVec - Eplus.toVec)).1,
      (EulerFrame.frame ((q (t + τE)).toVec - Eplus.toVec)).2)) =
      fun t => (q (t + τE)).b := by
    funext t; rw [Prod.mk.eta, fbE_frame]; rfl
  rw [eL] at iL
  rw [eE] at iE
  obtain ⟨ψm, ψp, hm, hp, hΔ⟩ := hq.rot
  have hcont : Continuous fun t => (q t).b :=
    continuous_iff_continuousAt.mpr fun t => (hq.sol.hb t).continuousAt
  have IL : ∫ t in Iic 0, (q (t + τL)).b = ψ τL - ψm := by
    have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := 0) (m := ψm)
      (f := fun t => ψ (t + τL)) (f' := fun t => (q (t + τL)).b)
      (fun t _ => HasDerivAt.comp_add_const t τL (hq.hψ (t + τL))) iL
      (hm.comp (tendsto_atBot_add_const_right _ τL tendsto_id))
    rw [h]; simp only [zero_add]
  have IE : ∫ t in Ioi 0, (q (t + τE)).b = ψp - ψ τE := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (m := ψp)
      (f := fun t => ψ (t + τE)) (f' := fun t => (q (t + τE)).b)
      (fun t _ => HasDerivAt.comp_add_const t τE (hq.hψ (t + τE))) iE
      (hp.comp (tendsto_atTop_add_const_right _ τE tendsto_id))
    rw [h]; simp only [zero_add]
  have IM : (∫ t in τL..τE, (q t).b) = ψ τE - ψ τL :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hq.hψ t)
      (hcont.intervalIntegrable _ _)
  refine ⟨iL, iE, ψm, ψp, hΔ, IL, IE, IM, ?_⟩
  rw [IL, IE, IM, hΔ]
  ring

/-! ## (R4) The rotation along a shadow orbit -/

/-- The connecting orbit after the shift `τL`, as a backward orbit in the form of the passage
theorems. -/
lemma past_orbit {q : ℝ → State} {ℓL LL ρL : ℝ} {ΦL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {τL : ℝ} {A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3}
    (hP : PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
      (√6 / 2) ℓL ρL LL ΦL τL A₀) :
    Cone.BackwardOrbit
      (fun z => LagrangeFrame.A z.1 + (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame z
        - LagrangeFrame.A z.1))
      (fun z => LagrangeFrame.D z.2 + (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame z
        - LagrangeFrame.D z.2))
      (closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL)
      (fun t => (LagrangeFrame.frame ((q (t + τL)).toVec - Lminus.toVec)).1)
      (fun t => (LagrangeFrame.frame ((q (t + τL)).toVec - Lminus.toVec)).2) 0 := by
  rw [Perron.field_eq_u, Perron.field_eq_s]; exact hP.orbit

/-- The connecting orbit after the shift `τE`, as a forward orbit in the form of the passage
theorems. -/
lemma future_orbit {q : ℝ → State} {ℓE LE ρE : ℝ} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    {τE : ℝ} {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓE ρE LE ΨE τE B₀) :
    Cone.ForwardOrbit
      (fun z => EulerFrame.A z.1 + (adaptedU fieldVec Eplus.toVec EulerFrame.frame z
        - EulerFrame.A z.1))
      (fun z => EulerFrame.D z.2 + (adaptedS fieldVec Eplus.toVec EulerFrame.frame z
        - EulerFrame.D z.2))
      (closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE)
      (fun t => (EulerFrame.frame ((q (t + τE)).toVec - Eplus.toVec)).1)
      (fun t => (EulerFrame.frame ((q (t + τE)).toVec - Eplus.toVec)).2) 0 := by
  rw [Perron.field_eq_u, Perron.field_eq_s]; exact hF.orbit

lemma fbL_q (q : ℝ → State) (τL : ℝ) :
    (fun t => fbL ((LagrangeFrame.frame ((q (t + τL)).toVec - Lminus.toVec)).1,
      (LagrangeFrame.frame ((q (t + τL)).toVec - Lminus.toVec)).2)) =
      fun t => (q (t + τL)).b := by
  funext t; rw [Prod.mk.eta, fbL_frame]; rfl

lemma fbE_q (q : ℝ → State) (τE : ℝ) :
    (fun t => fbE ((EulerFrame.frame ((q (t + τE)).toVec - Eplus.toVec)).1,
      (EulerFrame.frame ((q (t + τE)).toVec - Eplus.toVec)).2)) =
      fun t => (q (t + τE)).b := by
  funext t; rw [Prod.mk.eta, fbE_frame]; rfl

/-- **The passage at `Lminus`.** The angle integral along a passage of duration `σ` in the box at
`Lminus` is the integral along the forward orbit with the same entrance stable coordinate plus
the integral of `b` along the connecting orbit before `τL`, up to `C (1 + σ) e^{-cσ}` and a term
Lipschitz in the distance of the exit unstable coordinate to that of the connecting orbit. -/
theorem lagrange_piece {q : ℝ → State} {ℓL LL ρL : ℝ}
    {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    {τL : ℝ} {A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3}
    (hP : PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
      (√6 / 2) ℓL ρL LL ΦL τL A₀)
    {σ : ℝ} (hσ : 0 ≤ σ) {Y : ℝ → Fin 6 → ℝ}
    (hY : ∀ t ∈ Icc 0 σ, HasDerivAt Y (fieldVec (Y t)) t)
    (hm : ∀ t ∈ Icc 0 σ, LagrangeFrame.frame (Y t - Lminus.toVec) ∈
      closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL)
    (hadm : ‖(LagrangeFrame.frame (Y σ - Lminus.toVec)).1‖ + ℓL * ρL / (√6 / 2) ≤ ρL)
    {uS sS : ℝ → LagrangeFrame.E3}
    (oS : Cone.ForwardOrbit
      (fun z => LagrangeFrame.A z.1 + (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame z
        - LagrangeFrame.A z.1))
      (fun z => LagrangeFrame.D z.2 + (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame z
        - LagrangeFrame.D z.2))
      (closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL) uS sS 0)
    (hS0 : sS 0 = (LagrangeFrame.frame (Y 0 - Lminus.toVec)).2) :
    |(∫ t in (0 : ℝ)..σ, Y t 3) - (∫ t in Ioi 0, fbL (uS t, sS t))
        - ∫ t in Iic 0, (q (t + τL)).b|
      ≤ NL * ρL * (2 * σ + 1 / (√6 / 2 - 2 * ℓL) + 1 / (LagrangeFrame.bL - 2 * ℓL))
          * Real.exp (-(min (√6 / 2 - 2 * ℓL) (LagrangeFrame.bL - 2 * ℓL) / 2) * σ)
        + NL * ‖(LagrangeFrame.frame (Y σ - Lminus.toVec)).1 - (baseL q τL).1‖
          / (√6 / 2 - 2 * ℓL) := by
  obtain ⟨hu, hs⟩ := passage_of_orbit (F := fieldVec) (p := Lminus.toVec) LagrangeFrame.frame
    LagrangeFrame.A LagrangeFrame.D hY
  obtain ⟨uU, sU, oU, hU0, -⟩ := hBL.exit_ex _ hadm
  have H := integral_passage_split_exp hBL.hyp hBL.gap4 hBL.gapa hBL.gapb hσ hu hs
    (fun t ht => hm t ht) oS hS0 oU hU0 NL_nonneg (fun z _ w _ => fbL_lip z w) fbL_zero
  have e1 : (fun t => fbL ((LagrangeFrame.frame (Y t - Lminus.toVec)).1,
      (LagrangeFrame.frame (Y t - Lminus.toVec)).2)) = fun t => Y t 3 := by
    funext t; rw [Prod.mk.eta, fbL_frame]
  rw [e1] at H
  have H2 := backward_integral_lipschitz hBL.hyp hBL.gap4 hBL.gapa hBL.gapb oU (past_orbit hP)
    NL_nonneg (fun z _ w _ => fbL_lip z w) fbL_zero
  rw [fbL_q, hU0, zero_add] at H2
  have hb : (LagrangeFrame.frame ((q τL).toVec - Lminus.toVec)).1 = (baseL q τL).1 := rfl
  rw [hb] at H2
  obtain ⟨l1, r1⟩ := abs_le.mp H
  obtain ⟨l2, r2⟩ := abs_le.mp H2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The passage at `Eplus`.** The angle integral along a passage of duration `τ` in the box at
`Eplus` (starting at time `T`) is the integral of `b` along the connecting orbit after `τE`, up
to `C (1 + τ) e^{-cτ}` and a term Lipschitz in the distance of the entrance stable coordinate to
that of the connecting orbit. The backward orbit at the exit contributes nothing (R2). -/
theorem euler_piece {q : ℝ → State} {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4}
    {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hBE : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓE LE ρE ΦE ΨE)
    {τE : ℝ} {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓE ρE LE ΨE τE B₀)
    {τ T : ℝ} (hτ : 0 ≤ τ) {Y : ℝ → Fin 6 → ℝ}
    (hY : ∀ t ∈ Icc T (T + τ), HasDerivAt Y (fieldVec (Y t)) t)
    (hm : ∀ t ∈ Icc T (T + τ), EulerFrame.frame (Y t - Eplus.toVec) ∈
      closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE)
    (hs0 : ‖(EulerFrame.frame (Y T - Eplus.toVec)).2‖ + ℓE * ρE / (vE / 4) ≤ ρE)
    (hu1 : ‖(EulerFrame.frame (Y (T + τ) - Eplus.toVec)).1‖ + ℓE * ρE / vE ≤ ρE) :
    |(∫ t in T..(T + τ), Y t 3) - ∫ t in Ioi 0, (q (t + τE)).b|
      ≤ NE * ρE * (2 * τ + 1 / (vE - 2 * ℓE) + 1 / (vE / 4 - 2 * ℓE))
          * Real.exp (-(min (vE - 2 * ℓE) (vE / 4 - 2 * ℓE) / 2) * τ)
        + NE * ‖(EulerFrame.frame (Y T - Eplus.toVec)).2 - (baseE q τE).2‖
          / (vE / 4 - 2 * ℓE) := by
  have hYs : ∀ t ∈ Icc 0 τ, HasDerivAt (fun t => Y (t + T)) (fieldVec (Y (t + T))) t :=
    fun t ht => HasDerivAt.comp_add_const t T (hY (t + T) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨hu, hs⟩ := passage_of_orbit (F := fieldVec) (p := Eplus.toVec) EulerFrame.frame
    EulerFrame.A EulerFrame.D hYs
  obtain ⟨uS, sS, oS, hS0, -⟩ :=
    hBE.entrance_ex (EulerFrame.frame (Y (0 + T) - Eplus.toVec)).2 (by rw [zero_add]; exact hs0)
  obtain ⟨uU, sU, oU, hU0, -⟩ :=
    hBE.exit_ex (EulerFrame.frame (Y (τ + T) - Eplus.toVec)).1 (by rw [add_comm τ T]; exact hu1)
  have H := integral_passage_split_exp hBE.hyp hBE.gap4 hBE.gapa hBE.gapb hτ hu hs
    (fun t ht => hm (t + T) ⟨by linarith [ht.1], by linarith [ht.2]⟩) oS hS0 oU hU0 NE_nonneg
    (fun z _ w _ => fbE_lip z w) fbE_zero
  have Z := euler_backward_integral_zero hBE oU (by rw [hU0, add_comm τ T]; exact hu1)
  rw [Z] at H
  have e1 : (fun t => fbE ((EulerFrame.frame (Y (t + T) - Eplus.toVec)).1,
      (EulerFrame.frame (Y (t + T) - Eplus.toVec)).2)) = fun t => Y (t + T) 3 := by
    funext t; rw [Prod.mk.eta, fbE_frame]
  rw [e1] at H
  have cv : (∫ t in (0 : ℝ)..τ, Y (t + T) 3) = ∫ t in T..(T + τ), Y t 3 := by
    rw [intervalIntegral.integral_comp_add_right (fun t => Y t 3) T, zero_add, add_comm τ T]
  rw [cv] at H
  have H2 := forward_integral_lipschitz hBE.hyp hBE.gap4 hBE.gapa hBE.gapb oS (future_orbit hF)
    NE_nonneg (fun z _ w _ => fbE_lip z w) fbE_zero
  rw [fbE_q, hS0, zero_add, zero_add] at H2
  have hb : (EulerFrame.frame ((q τE).toVec - Eplus.toVec)).2 = (baseE q τE).2 := rfl
  rw [hb] at H2
  obtain ⟨l1, r1⟩ := abs_le.mp H
  obtain ⟨l2, r2⟩ := abs_le.mp H2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The transit.** Along the transit the angle integral is that of the connecting orbit over
`[τL, τE]` up to `η (τE - τL)` when the shadow orbit stays `η`-close. -/
theorem transit_piece {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    {τL τE σ η : ℝ} (hτ : τL ≤ τE) {Y : ℝ → Fin 6 → ℝ}
    (hY : ∀ t ∈ Icc σ (σ + (τE - τL)), HasDerivAt Y (fieldVec (Y t)) t)
    (hc : ∀ t ∈ Icc σ (σ + (τE - τL)), ‖Y t - (q (t + (τL - σ))).toVec‖ ≤ η) :
    |(∫ t in σ..(σ + (τE - τL)), Y t 3) - ∫ t in τL..τE, (q t).b| ≤ η * (τE - τL) := by
  have h := abs_integral_b_sub_le (y := Y) (y' := fun t => (q (t + (τL - σ))).toVec)
    (by linarith) hY
    (fun t _ => HasDerivAt.comp_add_const t (τL - σ) (hq.sol.hasDerivAt_toVec (t + (τL - σ))))
    hc
  have e2 : (∫ t in σ..(σ + (τE - τL)), (State.ofVec (Y t)).b) =
      ∫ t in σ..(σ + (τE - τL)), Y t 3 := rfl
  have e3 : (∫ t in σ..(σ + (τE - τL)), (State.ofVec ((q (t + (τL - σ))).toVec)).b) =
      ∫ t in σ..(σ + (τE - τL)), (q (t + (τL - σ))).b := rfl
  have e4 : (∫ t in σ..(σ + (τE - τL)), (q (t + (τL - σ))).b) = ∫ t in τL..τE, (q t).b := by
    rw [intervalIntegral.integral_comp_add_right (fun t => (q t).b) (τL - σ),
      show σ + (τL - σ) = τL by ring, show σ + (τE - τL) + (τL - σ) = τE by ring]
  rw [e2, e3, e4, show σ + (τE - τL) - σ = τE - τL by ring] at h
  exact h

/-- `(2 s + k) e^{-c' s} ≤ (2 + k) (1 + s) e^{-c s}` for `s, k ≥ 0` and `c ≤ c'`. -/
lemma lin_exp_le {s k c c' : ℝ} (hs : 0 ≤ s) (hk : 0 ≤ k) (hc : c ≤ c') :
    (2 * s + k) * Real.exp (-c' * s) ≤ (2 + k) * ((1 + s) * Real.exp (-c * s)) := by
  have h1 : Real.exp (-c' * s) ≤ Real.exp (-c * s) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : 2 * s + k ≤ (2 + k) * (1 + s) := by nlinarith
  have h3 := mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
  calc (2 * s + k) * Real.exp (-c' * s) ≤ (2 + k) * (1 + s) * Real.exp (-c * s) := h3
    _ = (2 + k) * ((1 + s) * Real.exp (-c * s)) := by ring

/-- `e^{-β s} ≤ (1 + s) e^{-c s}` for `s ≥ 0` and `c ≤ β`. -/
lemma exp_le_lin_exp {s c β : ℝ} (hs : 0 ≤ s) (hc : c ≤ β) :
    Real.exp (-β * s) ≤ (1 + s) * Real.exp (-c * s) := by
  have h1 : Real.exp (-β * s) ≤ Real.exp (-c * s) := Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (-c * s) ≤ (1 + s) * Real.exp (-c * s) := by
    nlinarith [Real.exp_pos (-c * s)]
  linarith

set_option maxHeartbeats 1000000 in
/-- **(R4) The rotation along a shadow orbit.** For a connecting orbit `q` with past end at `τL`
and future end at `τE` in the two boxes, a unit direction `e` and a closeness constant `C`, there
are constants `K ≥ 0`, `c > 0` such that every solution `Y` on `[0, σ + (τE - τL) + τ]` made of a
passage of duration `σ` in the box at `Lminus` (exit unstable coordinate `κ₀ + μ e`), a transit
`C (|μ| + e^{-(bL - 2ℓL) σ})`-close to `q`, and a passage of duration `τ` in the box at `Eplus`
(entrance `C (|μ| + e^{-(bL - 2ℓL) σ})`-close to the connecting orbit), with admissible ends,
satisfies

  `|∫₀^{σ + (τE - τL) + τ} b - (IS + Δ)| ≤ K (|μ| + (1 + σ) e^{-cσ} + (1 + τ) e^{-cτ})`,

where `IS = ∫_{(0, ∞)} b` along any forward orbit in the box at `Lminus` with the same entrance
stable coordinate as `Y`. -/
theorem rotation_estimate {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hBE : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓE LE ρE ΦE ΨE)
    {τL τE : ℝ} (hτ : τL ≤ τE) {A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3}
    {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hP : PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
      (√6 / 2) ℓL ρL LL ΦL τL A₀)
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓE ρE LE ΨE τE B₀)
    {e : LagrangeFrame.E3} (he : ‖e‖ = 1) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K ≥ 0, ∃ c > 0, ∀ (σ τ μ : ℝ) (Y : ℝ → Fin 6 → ℝ) (uS sS : ℝ → LagrangeFrame.E3),
      0 ≤ σ → 0 ≤ τ →
      (∀ t ∈ Icc 0 (σ + (τE - τL) + τ), HasDerivAt Y (fieldVec (Y t)) t) →
      (∀ t ∈ Icc 0 σ, LagrangeFrame.frame (Y t - Lminus.toVec) ∈
        closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL) →
      (LagrangeFrame.frame (Y σ - Lminus.toVec)).1 = (baseL q τL).1 + μ • e →
      ‖(baseL q τL).1 + μ • e‖ + ℓL * ρL / (√6 / 2) ≤ ρL →
      (∀ t ∈ Icc σ (σ + (τE - τL)), ‖Y t - (q (t + (τL - σ))).toVec‖ ≤
        C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ))) →
      ‖EulerFrame.frame (Y (σ + (τE - τL)) - Eplus.toVec) - baseE q τE‖ ≤
        C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) →
      ‖(EulerFrame.frame (Y (σ + (τE - τL)) - Eplus.toVec)).2‖ + ℓE * ρE / (vE / 4) ≤ ρE →
      (∀ t ∈ Icc (σ + (τE - τL)) (σ + (τE - τL) + τ), EulerFrame.frame (Y t - Eplus.toVec) ∈
        closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE) →
      ‖(EulerFrame.frame (Y (σ + (τE - τL) + τ) - Eplus.toVec)).1‖ + ℓE * ρE / vE ≤ ρE →
      Cone.ForwardOrbit
        (fun z => LagrangeFrame.A z.1 + (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame z
          - LagrangeFrame.A z.1))
        (fun z => LagrangeFrame.D z.2 + (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame z
          - LagrangeFrame.D z.2))
        (closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL) uS sS 0 →
      sS 0 = (LagrangeFrame.frame (Y 0 - Lminus.toVec)).2 →
      |(∫ t in (0 : ℝ)..(σ + (τE - τL) + τ), Y t 3) - ((∫ t in Ioi 0, fbL (uS t, sS t)) + Δ)|
        ≤ K * (|μ| + (1 + σ) * Real.exp (-c * σ) + (1 + τ) * Real.exp (-c * τ)) := by
  obtain ⟨αL, hαL⟩ : ∃ x, x = √6 / 2 - 2 * ℓL := ⟨_, rfl⟩
  obtain ⟨βL, hβL⟩ : ∃ x, x = LagrangeFrame.bL - 2 * ℓL := ⟨_, rfl⟩
  obtain ⟨αE, hαE⟩ : ∃ x, x = vE - 2 * ℓE := ⟨_, rfl⟩
  obtain ⟨βE, hβE⟩ : ∃ x, x = vE / 4 - 2 * ℓE := ⟨_, rfl⟩
  have pαL : 0 < αL := by rw [hαL]; linarith [hBL.gapa]
  have pβL : 0 < βL := by rw [hβL]; linarith [hBL.gapb]
  have pαE : 0 < αE := by rw [hαE]; linarith [hBE.gapa]
  have pβE : 0 < βE := by rw [hβE]; linarith [hBE.gapb]
  obtain ⟨cL, hcL⟩ : ∃ x, x = min αL βL / 2 := ⟨_, rfl⟩
  obtain ⟨cE, hcE⟩ : ∃ x, x = min αE βE / 2 := ⟨_, rfl⟩
  have pcL : 0 < cL := by rw [hcL]; exact half_pos (lt_min pαL pβL)
  have pcE : 0 < cE := by rw [hcE]; exact half_pos (lt_min pαE pβE)
  have cLβ : cL ≤ βL := by
    rw [hcL]; have := min_le_right αL βL; linarith
  obtain ⟨c, hc⟩ : ∃ x, x = min cL cE := ⟨_, rfl⟩
  have pc : 0 < c := by rw [hc]; exact lt_min pcL pcE
  have hccL : c ≤ cL := by rw [hc]; exact min_le_left _ _
  have hccE : c ≤ cE := by rw [hc]; exact min_le_right _ _
  obtain ⟨kL, hkL⟩ : ∃ x, x = 1 / αL + 1 / βL := ⟨_, rfl⟩
  obtain ⟨kE, hkE⟩ : ∃ x, x = 1 / αE + 1 / βE := ⟨_, rfl⟩
  have pkL : 0 ≤ kL := by rw [hkL]; positivity
  have pkE : 0 ≤ kE := by rw [hkE]; positivity
  obtain ⟨M, hM⟩ : ∃ x, x = τE - τL := ⟨_, rfl⟩
  have pM : 0 ≤ M := by rw [hM]; linarith
  have pρL := hBL.hρ
  have pρE := hBE.hρ
  have pNL := NL_nonneg
  have pNE := NE_nonneg
  obtain ⟨K1, hK1⟩ : ∃ x, x = NL * ρL * (2 + kL) + C * M + NE * C / βE := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ x, x = NL / αL + C * M + NE * C / βE := ⟨_, rfl⟩
  obtain ⟨K3, hK3⟩ : ∃ x, x = NE * ρE * (2 + kE) := ⟨_, rfl⟩
  have pK1 : 0 ≤ K1 := by rw [hK1]; positivity
  have pK2 : 0 ≤ K2 := by rw [hK2]; positivity
  have pK3 : 0 ≤ K3 := by rw [hK3]; positivity
  refine ⟨K1 + K2 + K3, by linarith, c, pc, ?_⟩
  intro σ τ μ Y uS sS hσ hτ' hY hmL hYσ hκ hcl hzT hzadm hmE huB oS hS0
  -- the three pieces
  have HL := lagrange_piece hBL hP hσ (fun t ht => hY t ⟨ht.1, by linarith [ht.2]⟩) hmL
    (by rw [hYσ]; exact hκ) oS hS0
  rw [hYσ, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs] at HL
  rw [← hαL, ← hβL, ← hcL] at HL
  have HM := transit_piece hq hτ (fun t ht => hY t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    hcl
  have HE := euler_piece hBE hF (T := σ + (τE - τL)) hτ'
    (fun t ht => hY t ⟨by linarith [ht.1], ht.2⟩) hmE hzadm huB
  rw [← hαE, ← hβE, ← hcE] at HE
  have hsnd : ‖(EulerFrame.frame (Y (σ + (τE - τL)) - Eplus.toVec)).2 - (baseE q τE).2‖ ≤
      C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) :=
    (norm_snd_le (EulerFrame.frame (Y (σ + (τE - τL)) - Eplus.toVec) - baseE q τE)).trans hzT
  have hsnd' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsnd pNE) pβE.le
  rw [← hβL] at hsnd' HM
  obtain ⟨-, -, -, -, -, -, -, -, hsum⟩ := connecting_tails hq hBL hBE hP hF
  -- the split of the integral
  have gc : ContinuousOn (fun t => Y t 3) (Icc 0 (σ + (τE - τL) + τ)) := fun t ht =>
    ((continuous_apply 3).continuousAt.comp (hY t ht).continuousAt).continuousWithinAt
  have i1 : IntervalIntegrable (fun t => Y t 3) volume 0 σ :=
    (gc.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hσ
  have i2 : IntervalIntegrable (fun t => Y t 3) volume σ (σ + (τE - τL)) :=
    (gc.mono (Icc_subset_Icc hσ (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have i3 : IntervalIntegrable (fun t => Y t 3) volume (σ + (τE - τL)) (σ + (τE - τL) + τ) :=
    (gc.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have split : (∫ t in (0 : ℝ)..(σ + (τE - τL) + τ), Y t 3) =
      (∫ t in (0 : ℝ)..σ, Y t 3) + (∫ t in σ..(σ + (τE - τL)), Y t 3) +
        ∫ t in (σ + (τE - τL))..(σ + (τE - τL) + τ), Y t 3 := by
    rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3]
  -- the raw bound
  obtain ⟨X, hX⟩ : ∃ x, x = (1 + σ) * Real.exp (-c * σ) := ⟨_, rfl⟩
  obtain ⟨Yv, hYv⟩ : ∃ x, x = (1 + τ) * Real.exp (-c * τ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ x, x = Real.exp (-βL * σ) := ⟨_, rfl⟩
  rw [← hE] at hsnd' HM
  have HM' : |(∫ t in σ..(σ + (τE - τL)), Y t 3) - ∫ t in τL..τE, (q t).b| ≤
      C * (|μ| + E) * M := by rw [hM]; exact HM
  have pE : 0 ≤ E := by rw [hE]; exact (Real.exp_pos _).le
  have pX : 0 ≤ X := by rw [hX]; positivity
  have pYv : 0 ≤ Yv := by rw [hYv]; positivity
  have f1 := lin_exp_le hσ pkL hccL
  have f2 : E ≤ X := by rw [hE, hX]; exact exp_le_lin_exp hσ (hccL.trans cLβ)
  have f3 := lin_exp_le hτ' pkE hccE
  rw [← hX] at f1
  rw [← hYv] at f3
  have g1 : NL * ρL * (2 * σ + kL) * Real.exp (-cL * σ) ≤ NL * ρL * ((2 + kL) * X) := by
    have := mul_le_mul_of_nonneg_left f1 (mul_nonneg pNL pρL.le)
    calc NL * ρL * (2 * σ + kL) * Real.exp (-cL * σ)
        = NL * ρL * ((2 * σ + kL) * Real.exp (-cL * σ)) := by ring
      _ ≤ _ := this
  have g4 : NE * ρE * (2 * τ + kE) * Real.exp (-cE * τ) ≤ NE * ρE * ((2 + kE) * Yv) := by
    have := mul_le_mul_of_nonneg_left f3 (mul_nonneg pNE pρE.le)
    calc NE * ρE * (2 * τ + kE) * Real.exp (-cE * τ)
        = NE * ρE * ((2 * τ + kE) * Real.exp (-cE * τ)) := by ring
      _ ≤ _ := this
  have g2 : C * M * E ≤ C * M * X := mul_le_mul_of_nonneg_left f2 (mul_nonneg hC pM)
  have g3 : NE * C / βE * E ≤ NE * C / βE * X :=
    mul_le_mul_of_nonneg_left f2 (by positivity)
  have e2 : 2 * σ + 1 / αL + 1 / βL = 2 * σ + kL := by rw [hkL]; ring
  have e3 : 2 * τ + 1 / αE + 1 / βE = 2 * τ + kE := by rw [hkE]; ring
  rw [e2] at HL
  rw [e3] at HE
  have hfin : NL * ρL * (2 * σ + kL) * Real.exp (-cL * σ) + NL * |μ| / αL + C * (|μ| + E) * M
      + (NE * ρE * (2 * τ + kE) * Real.exp (-cE * τ) + NE * (C * (|μ| + E)) / βE)
      ≤ K1 * X + K2 * |μ| + K3 * Yv := by
    have q1 : NL * |μ| / αL + C * (|μ| + E) * M + NE * (C * (|μ| + E)) / βE =
        (NL / αL + C * M + NE * C / βE) * |μ| + C * M * E + NE * C / βE * E := by ring
    have q2 : K1 * X + K2 * |μ| + K3 * Yv =
        NL * ρL * ((2 + kL) * X) + C * M * X + NE * C / βE * X
          + (NL / αL + C * M + NE * C / βE) * |μ| + NE * ρE * ((2 + kE) * Yv) := by
      rw [hK1, hK2, hK3]; ring
    rw [q2]
    linarith only [q1, g1, g2, g3, g4]
  have hK : K1 * X + K2 * |μ| + K3 * Yv ≤ (K1 + K2 + K3) * (|μ| + X + Yv) := by
    have a1 := mul_nonneg (add_nonneg pK2 pK3) pX
    have a2 := mul_nonneg (add_nonneg pK1 pK3) (abs_nonneg μ)
    have a3 := mul_nonneg (add_nonneg pK1 pK2) pYv
    have a4 : (K1 + K2 + K3) * (|μ| + X + Yv) = K1 * X + K2 * |μ| + K3 * Yv
        + ((K2 + K3) * X + (K1 + K3) * |μ| + (K1 + K2) * Yv) := by ring
    linarith only [a1, a2, a3, a4]
  rw [← hX, ← hYv]
  rw [split]
  obtain ⟨l1, r1⟩ := abs_le.mp HL
  obtain ⟨l2, r2⟩ := abs_le.mp HM'
  obtain ⟨l3, r3⟩ := abs_le.mp HE
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [l1, l2, l3, hsnd', hsum, hfin, hK]
  · linarith only [r1, r2, r3, hsnd', hsum, hfin, hK]

/-! ## (R4) Passing to the limit -/

/-- `(1 + s) e^{-cs} → 0` as `s → ∞`, for `c > 0`. -/
lemma tendsto_lin_exp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℝ => (1 + s) * Real.exp (-c * s)) atTop (𝓝 0) := by
  have hcs : Tendsto (fun s : ℝ => c * s) atTop atTop := tendsto_id.const_mul_atTop hc
  have h1 : Tendsto (fun s : ℝ => Real.exp (-(c * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hcs
  have h2 : Tendsto (fun s : ℝ => (c * s) ^ 1 * Real.exp (-(c * s))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hcs
  have h3 := h1.add (h2.const_mul c⁻¹)
  rw [mul_zero, add_zero] at h3
  refine h3.congr (fun s => ?_)
  have hc0 := hc.ne'
  simp only [pow_one, neg_mul]
  field_simp
  try ring

/-- A time in a window around `a t` is eventually large. -/
lemma ge_of_window {a w S : ℝ} (ha : 0 < a) :
    ∃ T, ∀ t ≥ T, ∀ σ, |σ - a * t| ≤ w → S ≤ σ := by
  refine ⟨(S + w) / a, fun t ht σ hσ => ?_⟩
  rw [ge_iff_le, div_le_iff₀ ha] at ht
  have := (abs_le.mp hσ).1
  nlinarith

/-- The bound of `rotation_estimate` is small for small `|μ|` and large `σ, τ`. -/
lemma small_of_ge {K c ε : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hε : 0 < ε) :
    ∃ μ₁ > 0, ∃ S, ∀ σ τ μ : ℝ, |μ| ≤ μ₁ → S ≤ σ → S ≤ τ →
      K * (|μ| + (1 + σ) * Real.exp (-c * σ) + (1 + τ) * Real.exp (-c * τ)) < ε := by
  obtain ⟨δ, hδ⟩ : ∃ x, x = ε / (3 * (K + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδε : δ * (3 * (K + 1)) = ε := by rw [hδ]; field_simp
  obtain ⟨S, hS⟩ := eventually_atTop.mp ((tendsto_lin_exp hc).eventually (gt_mem_nhds hδ0))
  refine ⟨δ, hδ0, S, fun σ τ μ hμ hσ hτ => ?_⟩
  have h1 := hS σ hσ
  have h2 := hS τ hτ
  have h3 : |μ| + (1 + σ) * Real.exp (-c * σ) + (1 + τ) * Real.exp (-c * τ) ≤ 3 * δ := by
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hK
  have h5 : K * (3 * δ) = ε - 3 * δ := by rw [← hδε]; ring
  linarith only [h4, h5, hδ0]

/-- **(R4) Eventual smallness in terms of the winding times.** For `σ` in the window
`|σ - vE t / √6| ≤ W / √6` and `τ` in the window `|τ - t| ≤ π / (2ω)` of `exists_reduced_shadow`,
the bound of `rotation_estimate` is below any `ε > 0` for `|μ|` small and `t` large. -/
theorem eventually_small {K c ε W : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hε : 0 < ε) :
    ∃ μ₁ > 0, ∃ T, ∀ t ≥ T, ∀ σ τ μ : ℝ, |μ| ≤ μ₁ → |σ - vE * t / √6| ≤ W / √6 →
      |τ - t| ≤ Real.pi / (2 * RestMargins.omega) →
      K * (|μ| + (1 + σ) * Real.exp (-c * σ) + (1 + τ) * Real.exp (-c * τ)) < ε := by
  obtain ⟨μ₁, hμ₁, S, HS⟩ := small_of_ge hK hc hε
  have ha : 0 < vE / √6 := div_pos vE_pos LagrangeFrame.sqrt_six_pos
  obtain ⟨T1, H1⟩ := ge_of_window (w := W / √6) (S := S) ha
  obtain ⟨T2, H2⟩ := ge_of_window (w := Real.pi / (2 * RestMargins.omega)) (S := S) one_pos
  refine ⟨μ₁, hμ₁, max T1 T2, fun t ht σ τ μ hμ hσ hτ => HS σ τ μ hμ ?_ ?_⟩
  · refine H1 t (le_of_max_le_left ht) σ ?_
    rwa [show vE / √6 * t = vE * t / √6 by ring]
  · refine H2 t (le_of_max_le_right ht) τ ?_
    rwa [one_mul]

set_option maxHeartbeats 1000000 in
/-- **(R4) The rotation along the shadow orbits, limit form.** In the setting of
`rotation_estimate`: for every `ε > 0` there are `μ₁ > 0` and `T` such that every shadow orbit
of the form of `rotation_estimate` with winding time `t ≥ T` (`σ` and `τ` in the windows of
`exists_reduced_shadow`) and `|μ| ≤ μ₁` has its angle integral within `ε` of `IS + Δ`. The
admissibility of the exit unstable coordinate at `Lminus` and of the entrance stable coordinate
at `Eplus` is derived here from the strictness of the two ends; the admissibility of the exit
unstable coordinate at `Eplus` is a hypothesis (it is `ChartData.adm`). -/
theorem rotation_limit {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hBE : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓE LE ρE ΦE ΨE)
    {τL τE : ℝ} (hτ : τL ≤ τE) {A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3}
    {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hP : PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
      (√6 / 2) ℓL ρL LL ΦL τL A₀)
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓE ρE LE ΨE τE B₀)
    {e : LagrangeFrame.E3} (he : ‖e‖ = 1) {C W : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ₁ > 0, ∃ T, ∀ t ≥ T, ∀ (σ τ μ : ℝ) (Y : ℝ → Fin 6 → ℝ) (uS sS : ℝ → LagrangeFrame.E3),
      |μ| ≤ μ₁ → |σ - vE * t / √6| ≤ W / √6 → |τ - t| ≤ Real.pi / (2 * RestMargins.omega) →
      (∀ t ∈ Icc 0 (σ + (τE - τL) + τ), HasDerivAt Y (fieldVec (Y t)) t) →
      (∀ t ∈ Icc 0 σ, LagrangeFrame.frame (Y t - Lminus.toVec) ∈
        closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL) →
      (LagrangeFrame.frame (Y σ - Lminus.toVec)).1 = (baseL q τL).1 + μ • e →
      (∀ t ∈ Icc σ (σ + (τE - τL)), ‖Y t - (q (t + (τL - σ))).toVec‖ ≤
        C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ))) →
      ‖EulerFrame.frame (Y (σ + (τE - τL)) - Eplus.toVec) - baseE q τE‖ ≤
        C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) →
      (∀ t ∈ Icc (σ + (τE - τL)) (σ + (τE - τL) + τ), EulerFrame.frame (Y t - Eplus.toVec) ∈
        closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE) →
      ‖(EulerFrame.frame (Y (σ + (τE - τL) + τ) - Eplus.toVec)).1‖ + ℓE * ρE / vE ≤ ρE →
      Cone.ForwardOrbit
        (fun z => LagrangeFrame.A z.1 + (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame z
          - LagrangeFrame.A z.1))
        (fun z => LagrangeFrame.D z.2 + (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame z
          - LagrangeFrame.D z.2))
        (closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL) uS sS 0 →
      sS 0 = (LagrangeFrame.frame (Y 0 - Lminus.toVec)).2 →
      |(∫ t in (0 : ℝ)..(σ + (τE - τL) + τ), Y t 3) - ((∫ t in Ioi 0, fbL (uS t, sS t)) + Δ)|
        < ε := by
  obtain ⟨K, hK, c, hc, H⟩ := rotation_estimate hq hBL hBE hτ hP hF he hC
  have sL : ‖(baseL q τL).1‖ + ℓL * ρL / (√6 / 2) < ρL := hP.strict
  have sE : ‖(baseE q τE).2‖ + ℓE * ρE / (vE / 4) < ρE := hF.strict
  obtain ⟨mL, hmL⟩ : ∃ x, x = ρL - (‖(baseL q τL).1‖ + ℓL * ρL / (√6 / 2)) := ⟨_, rfl⟩
  obtain ⟨mE, hmE⟩ : ∃ x, x = ρE - (‖(baseE q τE).2‖ + ℓE * ρE / (vE / 4)) := ⟨_, rfl⟩
  have pmL : 0 < mL := by rw [hmL]; linarith
  have pmE : 0 < mE := by rw [hmE]; linarith
  have hβ : 0 < LagrangeFrame.bL - 2 * ℓL := by linarith [hBL.gapb]
  obtain ⟨S2, hS2, HS2⟩ := exists_exp_small (K := C) hβ (half_pos pmE)
  obtain ⟨μ₀, hμ₀, S1, HS1⟩ := small_of_ge hK hc hε
  obtain ⟨S, hS⟩ : ∃ x, x = max (max S1 S2) 0 := ⟨_, rfl⟩
  have hS1 : S1 ≤ S := by rw [hS]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hS2' : S2 ≤ S := by rw [hS]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hS0 : 0 ≤ S := by rw [hS]; exact le_max_right _ _
  have ha : 0 < vE / √6 := div_pos vE_pos LagrangeFrame.sqrt_six_pos
  obtain ⟨T1, H1⟩ := ge_of_window (w := W / √6) (S := S) ha
  obtain ⟨T2, H2⟩ := ge_of_window (w := Real.pi / (2 * RestMargins.omega)) (S := S) one_pos
  obtain ⟨μ₁, hμ₁⟩ : ∃ x, x = min μ₀ (min mL (mE / (2 * (C + 1)))) := ⟨_, rfl⟩
  have pμ₁ : 0 < μ₁ := by rw [hμ₁]; exact lt_min hμ₀ (lt_min pmL (by positivity))
  have hμ0 : μ₁ ≤ μ₀ := by rw [hμ₁]; exact min_le_left _ _
  have hμL : μ₁ ≤ mL := by rw [hμ₁]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hμE : μ₁ ≤ mE / (2 * (C + 1)) := by rw [hμ₁]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨μ₁, pμ₁, max T1 T2, fun t ht σ τ μ Y uS sS hμ hσw hτw hY hmL' hYσ hcl hzT hmE' huB oS
    hS0' => ?_⟩
  have hσS : S ≤ σ := H1 t (le_of_max_le_left ht) σ
    (by rwa [show vE / √6 * t = vE * t / √6 by ring])
  have hτS : S ≤ τ := H2 t (le_of_max_le_right ht) τ (by rwa [one_mul])
  have hσ : 0 ≤ σ := hS0.trans hσS
  have hτ0 : 0 ≤ τ := hS0.trans hτS
  -- admissibility at `Lminus`
  have hκ : ‖(baseL q τL).1 + μ • e‖ + ℓL * ρL / (√6 / 2) ≤ ρL := by
    have h1 : ‖(baseL q τL).1 + μ • e‖ ≤ ‖(baseL q τL).1‖ + |μ| := by
      calc ‖(baseL q τL).1 + μ • e‖ ≤ ‖(baseL q τL).1‖ + ‖μ • e‖ := norm_add_le _ _
        _ = ‖(baseL q τL).1‖ + |μ| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    linarith
  -- admissibility at `Eplus`
  have hzadm : ‖(EulerFrame.frame (Y (σ + (τE - τL)) - Eplus.toVec)).2‖ + ℓE * ρE / (vE / 4)
      ≤ ρE := by
    have h1 : ‖(EulerFrame.frame (Y (σ + (τE - τL)) - Eplus.toVec)).2 - (baseE q τE).2‖ ≤
        C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) :=
      (norm_snd_le (EulerFrame.frame (Y (σ + (τE - τL)) - Eplus.toVec) - baseE q τE)).trans hzT
    have h2 := norm_le_insert' (EulerFrame.frame (Y (σ + (τE - τL)) - Eplus.toVec)).2
      (baseE q τE).2
    have h3 := HS2 σ (hS2'.trans hσS)
    have h4 : C * |μ| ≤ mE / 2 := by
      have h5 : |μ| ≤ mE / (2 * (C + 1)) := hμ.trans hμE
      have h6 : |μ| * (2 * (C + 1)) ≤ mE := by rwa [le_div_iff₀ (by positivity)] at h5
      have h8 : |μ| * (2 * (C + 1)) = 2 * (C * |μ|) + 2 * |μ| := by ring
      linarith only [h6, h8, abs_nonneg μ]
    have h7 : C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) ≤ mE := by
      have : C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) =
          C * |μ| + C * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) := by ring
      linarith only [this, h3, h4]
    linarith
  have hest := H σ τ μ Y uS sS hσ hτ0 hY hmL' hYσ hκ hcl hzT hzadm hmE' huB oS hS0'
  exact lt_of_le_of_lt hest (HS1 σ τ μ (hμ.trans hμ0) (hS1.trans hσS) (hS1.trans hτS))

end

end CollinearScattering.RotationLimit
