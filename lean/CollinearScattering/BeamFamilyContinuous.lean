import CollinearScattering.BeamSide

/-!
# A continuous beam family at the chart points

`BeamSide.exists_beam_chart` gives,
for each point `(ξ, x, y)` of the beam chart, some beam member through the chart point. The
outcome map of the matched orbits needs the members to depend continuously on the chart
parameters. `exists_beam_chart_continuous` is `exists_beam_chart` with one more conclusion: the
state `(Qb 0, Pb 0)` of the member is `S₀ (ξ, x, y)` for a map `S₀` continuous on the chart box.

The proof is the proof of `exists_beam_chart` with
two additions: the continuity of the slope `rhoF` from `BeamChart.adapted_chart'` is kept, and
the members are the family members `Qf b` at `b = adPoint .. ξ x (σ y)`, which depend on `b`
Lipschitz continuously by item 3 of `BeamChart.FamData`.
-/

open Filter Topology Set Metric
open scoped RealInnerProductSpace

namespace CollinearScattering.BeamSide

open CollinearScattering CollinearScattering.Reduced CollinearScattering.Reduced.EulerFrame
open CollinearScattering.LongitudinalSign CollinearScattering.BeamChart
open CollinearScattering.EjectionOrbitReduced CollinearScattering.CollisionOrbitBodies

noncomputable section

set_option maxHeartbeats 2000000 in
/-- **The beam chart with a continuous choice of members.** As `exists_beam_chart`, and the
state at time `0` of the member at `(ξ, x, y)` is `S₀ (ξ, x, y)` with `S₀` continuous on the
chart box. -/
theorem exists_beam_chart_continuous {ℓL LL ρL ℓE LE ρE : ℝ}
    {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} {ΦE : E2 → E4} {ΨE : E4 → E2}
    (hB : ReducedShadow.Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE)
    (hLK : 2 * LE * (2 * CollinearSign.coneK) < 1)
    {α : Fin 3 → ℝ} (hα : α 0 + α 1 + α 2 = 0) (h01 : α 1 < α 0) (h12 : α 2 < α 1)
    {e f : Pt} (he : toC e = 1) (hf : toC f = Complex.I) :
    ∃ K : ReducedShadow.ChartData ℓE ρE ΦE, ∃ η₁ > 0, ∃ cZ : ℝ, 0 < cZ ∧ ∃ CZ ≥ 0,
      ∃ S₀ : ℝ × ℝ × ℝ → (Fin 3 → Pt) × (Fin 3 → Pt),
      ContinuousOn S₀ (ReducedShadow.pbox K.ξmax K.xmax K.ymax) ∧
      ∀ ξ x y, |ξ| ≤ K.ξmax → |x| ≤ K.xmax → |y| ≤ K.ymax →
      ∃ Qb Pb : ℝ → Fin 3 → Pt,
        GlobalGluing.NewtonOn 1 (fun _ => 1) Qb Pb (Ioi (-η₁)) ∧
        Qb 0 0 + Qb 0 1 + Qb 0 2 = 0 ∧ Pb 0 0 + Pb 0 1 + Pb 0 2 = 0 ∧
        (∀ i, Tendsto (fun t => Pb t i) atTop (𝓝 (-(α i • e)))) ∧
        GlobalGluing.redVec Qb Pb 0 = K.chart ξ x y ∧
        ‖jacobiZ₁ Qb 0 - (cZ : ℂ)‖ ≤ CZ * (|ξ| + |x| + |y|) ∧
        energy (jacobiZ₁ Qb 0) (jacobiZ₂ Qb 0) (jacobiZ₁ Pb 0) (jacobiZ₂ Pb 0)
          = (∑ i, α i ^ 2) / 2 ∧ (Qb 0, Pb 0) = S₀ (ξ, x, y) := by
  classical
  have he1 : ‖e‖ = 1 := norm_eq_one_of_toC he
  have hf1 : ‖f‖ = 1 := by rw [← abs_toC, hf, Complex.norm_I]
  have hBE := hB.hBE
  have hρE : 0 < ρE := hBE.hρ
  have hvE := vE_pos
  have hLE : 0 < LE := hBE.hL
  have hmarg : ℓE * ρE / vE < ρE / 2 := by
    rw [div_lt_iff₀ hvE]
    have := hBE.gapa
    nlinarith
  have hcR := CollinearSign.coneRadius_pos
  obtain ⟨Ms, hMsd⟩ : ∃ Ms, Ms = ‖(frame.symm : (E2 × E4) →L[ℝ] (Fin 6 → ℝ))‖ := ⟨_, rfl⟩
  have hMs : 0 ≤ Ms := by rw [hMsd]; exact norm_nonneg _
  obtain ⟨ρ₀, hρ₀d⟩ : ∃ ρ₀, ρ₀ = min (ρE / 4) (CollinearSign.coneRadius / (2 * (Ms + 1))) :=
    ⟨_, rfl⟩
  have hρ₀ : 0 < ρ₀ := by rw [hρ₀d]; exact lt_min (by positivity) (by positivity)
  have hρ₀E : ρ₀ ≤ ρE / 4 := by rw [hρ₀d]; exact min_le_left _ _
  have hρ₀c : Ms * ρ₀ ≤ CollinearSign.coneRadius / 2 := by
    have h := min_le_right (ρE / 4) (CollinearSign.coneRadius / (2 * (Ms + 1)))
    rw [← hρ₀d, le_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨q, p, β, Θ, Θ', r, κ', R, Vb, δ, C, C₂, Qf, Pf, hΘ, hΘΘ', hr, hκ, hR1, hLR, hθ, hβs,
    hβ01, hβ12, hδ, hC, hC₂, hF, hext, ⟨cZ, hcZ, hZq⟩, u₀, s₀, hbo, hu₀, hs₀⟩ :=
    exists_base_family hα h01 h12 he1 hρ₀
  have hR0 : 0 < R := by linarith
  obtain ⟨b₀, hb₀d⟩ : ∃ b₀ : Fin 3 → Pt, b₀ = fun i => β i • e := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d : Fin 3 → Pt, d = fun i => LongitudinalSign.cvec i • e := ⟨_, rfl⟩
  rw [← hb₀d] at hF hext hu₀ hs₀
  -- the base point in the adapted coordinates
  obtain ⟨z₀, hz₀d⟩ : ∃ z₀, z₀ = frame (chart Qf Pf Θ b₀ - Eplus.toVec) := ⟨_, rfl⟩
  rw [← hz₀d] at hu₀ hs₀
  have hz₀ : ‖z₀‖ ≤ ρ₀ := by
    have h := hbo.mem 0 le_rfl
    rw [mem_closedBall_zero_iff, hu₀, hs₀] at h
    exact h
  have hz₀1 : ‖z₀.1‖ ≤ ρE / 4 := (norm_fst_le z₀).trans (hz₀.trans hρ₀E)
  have hgraphE : z₀.2 = ΦE z₀.1 := by
    have hbo' : Cone.BackwardOrbit (adaptedU fieldVec Eplus.toVec frame)
        (adaptedS fieldVec Eplus.toVec frame) (closedBall (0 : E2 × E4) ρE) u₀ s₀ 0 :=
      ⟨hbo.du, hbo.ds, fun t ht => closedBall_subset_closedBall (by linarith) (hbo.mem t ht)⟩
    have h := (hBE.Φuniq u₀ s₀ hbo' (by rw [hu₀]; linarith)).1
    rw [hu₀, hs₀] at h
    exact h
  -- the globally Lipschitz modification of the graph
  obtain ⟨Φ', hΦ'd⟩ : ∃ Φ' : E2 → E4, Φ' = fun u => ΦE (FlowTaylor.retr (ρE / 2) u) := ⟨_, rfl⟩
  have hadm2 : ∀ u : E2, ‖u‖ ≤ ρE / 2 → ‖u‖ + ℓE * ρE / vE ≤ ρE := fun u hu => by linarith
  have hΦ'eq : ∀ u : E2, ‖u‖ ≤ ρE / 2 → Φ' u = ΦE u := fun u hu => by
    rw [hΦ'd]; simp only; rw [FlowTaylor.retr_of_le hu]
  have hΦ'lip : ∀ u v, ‖Φ' u - Φ' v‖ ≤ 2 * LE * ‖u - v‖ := by
    intro u v
    rw [hΦ'd]
    have h1 := hBE.Φlip _ _ (hadm2 _ (FlowTaylor.norm_retr_le (by linarith) u))
      (hadm2 _ (FlowTaylor.norm_retr_le (by linarith) v))
    have h2 := FlowTaylor.retr_lip (ρ := ρE / 2) (by linarith) u v
    calc _ ≤ LE * ‖FlowTaylor.retr (ρE / 2) u - FlowTaylor.retr (ρE / 2) v‖ := h1
      _ ≤ LE * (2 * ‖u - v‖) := mul_le_mul_of_nonneg_left h2 hLE.le
      _ = 2 * LE * ‖u - v‖ := by ring
  have hgraph' : (frame (chart Qf Pf Θ b₀ - Eplus.toVec)).2
      = Φ' (frame (chart Qf Pf Θ b₀ - Eplus.toVec)).1 := by
    rw [← hz₀d, hΦ'eq _ (by linarith), hgraphE]
  -- the cone condition on a smaller ball
  obtain ⟨δ', hδ', hδ'δ, Kc, hKc, -, -, hlipc, -⟩ := beam_chart_regular hΘ hr hδ hC hC₂ hF
  obtain ⟨δ'', hδ''d⟩ : ∃ δ'', δ'' = min δ' (CollinearSign.coneRadius / (2 * (Kc * C + 1))) :=
    ⟨_, rfl⟩
  have hδ'' : 0 < δ'' := by
    rw [hδ''d]; exact lt_min hδ' (div_pos hcR (by positivity))
  have hδ''δ' : δ'' ≤ δ' := by rw [hδ''d]; exact min_le_left _ _
  have hδ''δ : δ'' ≤ δ := hδ''δ'.trans hδ'δ
  have hδ''c : Kc * C * δ'' ≤ CollinearSign.coneRadius / 2 := by
    have h := min_le_right δ' (CollinearSign.coneRadius / (2 * (Kc * C + 1)))
    rw [← hδ''d, le_div_iff₀ (by positivity)] at h
    have : 0 ≤ Kc * C := mul_nonneg hKc hC
    nlinarith
  have hcone : ∀ b, ‖b - (fun i => β i • e)‖ ≤ δ'' →
      ‖chart Qf Pf Θ b - Eplus.toVec‖ ≤ CollinearSign.coneRadius := by
    intro b hb
    rw [← hb₀d] at hb
    have hb₀0 : ‖b₀ - b₀‖ ≤ δ' := by rw [sub_self, norm_zero]; exact hδ'.le
    have h1 := hlipc b₀ b hb₀0 (hb.trans hδ''δ')
    have h2 : ‖chart Qf Pf Θ b₀ - Eplus.toVec‖ ≤ Ms * ρ₀ := by
      have e1 : chart Qf Pf Θ b₀ - Eplus.toVec = frame.symm z₀ := by
        rw [hz₀d, ContinuousLinearEquiv.symm_apply_apply]
      rw [e1, hMsd]
      exact ((frame.symm : (E2 × E4) →L[ℝ] (Fin 6 → ℝ)).le_opNorm z₀).trans
        (mul_le_mul_of_nonneg_left hz₀ (norm_nonneg _))
    have h3 : Kc * C * ‖b - b₀‖ ≤ Kc * C * δ'' :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg hKc hC)
    have e2 : chart Qf Pf Θ b - Eplus.toVec
        = (chart Qf Pf Θ b - chart Qf Pf Θ b₀) + (chart Qf Pf Θ b₀ - Eplus.toVec) := by abel
    rw [e2]
    exact (norm_add_le _ _).trans (by linarith)
  have hF'' := famData_mono hF hδ''δ
  rw [hb₀d] at hF'' hgraph'
  have hα0 : α ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.zero_apply] at h0 h1
    linarith
  obtain ⟨cx, cy, hcx, hcy, -, -, hwy0, η, hη, Z₀, hZ₀, Cρ, Cl, Cz, LΛ, hCρ, hCl, hCz, hLΛ, ξ₁,
    hξ₁, hξ₁η, ⟨-, hρc, hρb⟩, hA1, hA2, hgc, hgb, hell, hbend, hsign, hsl, -, hbase, hGpos⟩ :=
    adapted_chart' (Φ := Φ') (L := 2 * LE) (α := α) he hf hΘ hr hκ hR1 hLR hθ
      (fun i => rfl : ∀ i, lineVel α e i = α i • e) hα hα0 hβs hβ01 hβ12 hδ'' hC hC₂ hF''
      hcone (by positivity) hLK hΦ'lip hgraph'
  rw [← hb₀d, ← hdd] at hA1 hA2 hgc hgb hell hbend hsign hsl hbase hGpos hρb hρc
  rw [← hb₀d] at hwy0 hF''
  -- the sign of the transverse coefficient
  obtain ⟨g0, hg0d⟩ : ∃ g0, g0 = wfun Qf Pf Θ f b₀ cy := ⟨_, rfl⟩
  rw [← hg0d] at hwy0 hgb
  obtain ⟨σ, hσd⟩ : ∃ σ : ℝ, σ = if 0 < g0 then 1 else -1 := ⟨_, rfl⟩
  have hσabs : |σ| = 1 := by rw [hσd]; split_ifs <;> simp
  have hσg : ∀ ξ, |ξ| ≤ η →
      σ * wfun Qf Pf Θ f (b₀ + ξ • d) cy = |wfun Qf Pf Θ f (b₀ + ξ • d) cy| := by
    intro ξ hξ
    have hp := (hgb ξ hξ).2
    rw [hσd]
    split_ifs with h
    · rcases mul_pos_iff.mp hp with ⟨-, hw⟩ | ⟨hg, -⟩
      · rw [one_mul, abs_of_pos hw]
      · exact (lt_irrefl 0 (lt_trans h hg)).elim
    · rcases mul_pos_iff.mp hp with ⟨hg, -⟩ | ⟨-, hw⟩
      · exact absurd hg h
      · rw [abs_of_neg hw]; ring
  have hσy : ∀ y : ℝ, |σ * y| = |y| := fun y => by rw [abs_mul, hσabs, one_mul]
  have hσy2 : ∀ y : ℝ, (σ * y) ^ 2 = y ^ 2 := fun y => by
    rw [← sq_abs (σ * y), hσy, sq_abs]
  -- the energy at the base point
  have hb₀s : b₀ 0 + b₀ 1 + b₀ 2 = 0 := by
    rw [hb₀d]; show β 0 • e + β 1 • e + β 2 • e = 0
    rw [← add_smul, ← add_smul, hβs, zero_smul]
  have hb₀0 : ‖b₀ - b₀‖ ≤ δ'' := by rw [sub_self, norm_zero]; exact hδ''.le
  have hαsq : 0 < (∑ i, α i ^ 2) / 2 := by
    have h1 : 0 < (α 0 - α 1) ^ 2 := by
      have : α 0 - α 1 ≠ 0 := by linarith only [h01]
      positivity
    simp only [Fin.sum_univ_three]
    have e : (α 0 - α 1) ^ 2 + (α 0 + α 1) ^ 2 = 2 * (α 0 ^ 2 + α 1 ^ 2) := by ring
    linarith only [h1, e, sq_nonneg (α 0 + α 1), sq_nonneg (α 2)]
  have hEb₀ := member_energy he1 hΘ hr hκ hR0 hα hF'' hb₀0 hb₀s
  have hGb : 0 < (State.ofVec (adChart Qf Pf Θ f b₀ d cx cy 0 0 0)).G := by
    refine hGpos 0 0 0 (by rw [abs_zero]; exact hη.le) (by rw [abs_zero]; exact hη.le)
      (by rw [abs_zero]; exact hη.le) ?_
    rw [adPoint_zero, zero_smul, add_zero, hEb₀]
    exact hαsq
  obtain ⟨Γ0, hΓ0d⟩ : ∃ Γ0, Γ0 = (State.ofVec (adChart Qf Pf Θ f b₀ d cx cy 0 0 0)).G := ⟨_, rfl⟩
  rw [← hΓ0d] at hGb
  -- continuity at the base point
  obtain ⟨Sη, hSηd⟩ : ∃ S : Set (ℝ × ℝ × ℝ), S = {w | |w.1| ≤ η ∧ |w.2.1| ≤ η ∧ |w.2.2| ≤ η} :=
    ⟨_, rfl⟩
  rw [← hSηd] at hA1 hA2
  have hS0 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ Sη := by
    rw [hSηd]; simp only [mem_setOf_eq, abs_zero]; exact ⟨hη.le, hη.le, hη.le⟩
  have hUc : ContinuousWithinAt (fun w : ℝ × ℝ × ℝ =>
      (frame (adChart Qf Pf Θ f b₀ d cx cy w.1 w.2.1 w.2.2 - Eplus.toVec)).1) Sη (0, 0, 0) :=
    hA2 _ hS0
  have hU0 : (frame (adChart Qf Pf Θ f b₀ d cx cy 0 0 0 - Eplus.toVec)).1 = z₀.1 := by
    rw [hbase, ← hz₀d]
  have hΦ'c : Continuous Φ' := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (2 * LE)) fun u v => ?_).continuous
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    exact hΦ'lip u v
  have hz₀mem : z₀ ∈ closedBall (0 : E2 × E4) ρE := by
    rw [mem_closedBall_zero_iff]; linarith only [hz₀, hρ₀E, hρE]
  have hpt : ((frame (adChart Qf Pf Θ f b₀ d cx cy 0 0 0 - Eplus.toVec)).1,
      Φ' (frame (adChart Qf Pf Θ f b₀ d cx cy 0 0 0 - Eplus.toVec)).1) = z₀ := by
    rw [hU0, hΦ'eq _ (by linarith only [hz₀1, hρE]), ← hgraphE]
  have hgamc : ContinuousAt EnergyCoordinate.gam
      ((frame (adChart Qf Pf Θ f b₀ d cx cy 0 0 0 - Eplus.toVec)).1,
        Φ' (frame (adChart Qf Pf Θ f b₀ d cx cy 0 0 0 - Eplus.toVec)).1) := by
    rw [hpt]
    exact (EnergyCoordinate.contDiffAt_gam (hB.regE z₀ hz₀mem)).continuousAt
  have hΓc : ContinuousWithinAt (fun w : ℝ × ℝ × ℝ => EnergyCoordinate.gam
      ((frame (adChart Qf Pf Θ f b₀ d cx cy w.1 w.2.1 w.2.2 - Eplus.toVec)).1,
        Φ' (frame (adChart Qf Pf Θ f b₀ d cx cy w.1 w.2.1 w.2.2 - Eplus.toVec)).1)) Sη (0, 0, 0) :=
    ContinuousAt.comp_continuousWithinAt (g := EnergyCoordinate.gam)
      (f := fun w : ℝ × ℝ × ℝ =>
        ((frame (adChart Qf Pf Θ f b₀ d cx cy w.1 w.2.1 w.2.2 - Eplus.toVec)).1,
          Φ' (frame (adChart Qf Pf Θ f b₀ d cx cy w.1 w.2.1 w.2.2 - Eplus.toVec)).1)) hgamc
      (hUc.prodMk (hΦ'c.continuousAt.comp_continuousWithinAt hUc))
  have hΓv : EnergyCoordinate.gam
      ((frame (adChart Qf Pf Θ f b₀ d cx cy 0 0 0 - Eplus.toVec)).1,
        Φ' (frame (adChart Qf Pf Θ f b₀ d cx cy 0 0 0 - Eplus.toVec)).1) = Γ0 := by
    rw [hpt, hΓ0d, hbase]
    show Gvec (Eplus.toVec + frame.symm z₀) = _
    rw [hz₀d, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
    rfl
  obtain ⟨εa, hεa, hUa⟩ := Metric.continuousWithinAt_iff.mp hUc (ρE / 4) (by positivity)
  obtain ⟨εb, hεb, hΓb⟩ := Metric.continuousWithinAt_iff.mp hΓc (Γ0 / 2) (half_pos hGb)
  -- the size of the parameter box
  obtain ⟨N, hNd⟩ : ∃ N, N = ‖cx‖ + ‖cy‖ := ⟨_, rfl⟩
  have hN : 0 ≤ N := by rw [hNd]; positivity
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = min (min ξ₁ (1 / (Cρ + 1))) (min (δ'' / (2 * N + 3))
      (min (εa / 2) (εb / 2))) := ⟨_, rfl⟩
  have hε : 0 < ε := by
    rw [hεd]
    exact lt_min (lt_min hξ₁ (by positivity)) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity)))
  have hεξ₁ : ε ≤ ξ₁ := by rw [hεd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hεη : ε ≤ η := hεξ₁.trans hξ₁η
  have hερ : Cρ * ε ≤ 1 := by
    have h : ε ≤ 1 / (Cρ + 1) := by
      rw [hεd]; exact (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith only [hCρ])] at h
    have e : ε * (Cρ + 1) = Cρ * ε + ε := by ring
    linarith only [h, e, hε]
  have hεδ : ε * (2 * N + 3) ≤ δ'' := by
    have h : ε ≤ δ'' / (2 * N + 3) := by
      rw [hεd]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    exact h
  have hεa2 : ε ≤ εa / 2 := by
    rw [hεd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεb2 : ε ≤ εb / 2 := by
    rw [hεd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the points of the box
  have hwpt : ∀ ξ x y : ℝ, |ξ| ≤ ε → |x| ≤ ε → |y| ≤ ε →
      (ξ, x, σ * y) ∈ Sη ∧ dist (ξ, x, σ * y) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) < εa ∧
        dist (ξ, x, σ * y) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) < εb := by
    intro ξ x y hξ hx hy
    have hd : dist (ξ, x, σ * y) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ≤ ε := by
      rw [Prod.dist_eq, Prod.dist_eq]
      simp only [Real.dist_eq, sub_zero]
      rw [hσy]
      exact max_le hξ (max_le hx hy)
    refine ⟨?_, by linarith only [hd, hεa2, hεa], by linarith only [hd, hεb2, hεb]⟩
    rw [hSηd]
    exact ⟨hξ.trans hεη, hx.trans hεη, by rw [hσy]; exact hy.trans hεη⟩
  obtain ⟨chartK, hchartK⟩ : ∃ g : ℝ → ℝ → ℝ → (Fin 6 → ℝ),
      g = fun ξ x y => adChart Qf Pf Θ f b₀ d cx cy ξ x (σ * y) := ⟨_, rfl⟩
  have FU : ∀ ξ x y : ℝ, |ξ| ≤ ε → |x| ≤ ε → |y| ≤ ε →
      ‖(ReducedShadow.cE (chartK ξ x y)).1‖ ≤ ρE / 2 := by
    intro ξ x y hξ hx hy
    obtain ⟨h1, h2, -⟩ := hwpt ξ x y hξ hx hy
    have h := hUa h1 h2
    rw [dist_eq_norm] at h
    try simp only at h
    rw [hU0] at h
    rw [hchartK]
    show ‖(frame (adChart Qf Pf Θ f b₀ d cx cy ξ x (σ * y) - Eplus.toVec)).1‖ ≤ ρE / 2
    have := norm_le_norm_add_norm_sub' (frame (adChart Qf Pf Θ f b₀ d cx cy ξ x (σ * y)
      - Eplus.toVec)).1 z₀.1
    linarith only [h, hz₀1, this]
  have FΓ : ∀ ξ x y : ℝ, |ξ| ≤ ε → |x| ≤ ε → |y| ≤ ε →
      Γ0 / 2 ≤ EnergyCoordinate.gam ((ReducedShadow.cE (chartK ξ x y)).1,
        ΦE (ReducedShadow.cE (chartK ξ x y)).1) := by
    intro ξ x y hξ hx hy
    rw [← hΦ'eq _ (FU ξ x y hξ hx hy)]
    obtain ⟨h1, -, h2⟩ := hwpt ξ x y hξ hx hy
    have h := hΓb h1 h2
    try simp only at h
    rw [hΓv, Real.dist_eq] at h
    rw [hchartK]
    have := (abs_sub_lt_iff.mp h).2
    show Γ0 / 2 ≤ EnergyCoordinate.gam
      ((frame (adChart Qf Pf Θ f b₀ d cx cy ξ x (σ * y) - Eplus.toVec)).1,
        Φ' (frame (adChart Qf Pf Θ f b₀ d cx cy ξ x (σ * y) - Eplus.toVec)).1)
    linarith only [this]
  have hlam : ∀ w : Fin 6 → ℝ, ‖(ReducedShadow.cE w).1‖ ≤ ρE / 2 →
      ReducedShadow.lam3 ΦE w = sgn Φ' w := by
    intro w hw
    show ((frame (w - Eplus.toVec)).2 - ΦE (frame (w - Eplus.toVec)).1) 3
      = ((frame (w - Eplus.toVec)).2 - Φ' (frame (w - Eplus.toVec)).1) 3
    rw [hΦ'eq _ hw]
  have hε0 : |(0 : ℝ)| ≤ ε := by rw [abs_zero]; exact hε.le
  -- the fields of the chart
  have Kcont : ContinuousOn (fun p : ℝ × ℝ × ℝ => chartK p.1 p.2.1 p.2.2)
      (ReducedShadow.pbox ε ε ε) := by
    subst hchartK
    have hc : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, σ * p.2.2) := by fun_prop
    refine ContinuousOn.comp (g := fun w : ℝ × ℝ × ℝ => adChart Qf Pf Θ f b₀ d cx cy w.1 w.2.1 w.2.2)
      (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, σ * p.2.2)) hA1 hc.continuousOn ?_
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hp
    exact (hwpt p.1 p.2.1 p.2.2 h1 h2 h3).1
  have Kadm : ∀ ξ x y, |ξ| ≤ ε → |x| ≤ ε → |y| ≤ ε →
      ‖(ReducedShadow.cE (chartK ξ x y)).1‖ + ℓE * ρE / vE ≤ ρE := fun ξ x y hξ hx hy =>
    hadm2 _ (FU ξ x y hξ hx hy)
  have Kpos : ∀ ξ, 0 < ξ → ξ ≤ ε → 0 < ReducedShadow.lam3 ΦE (chartK ξ 0 0) := by
    intro ξ h0 hξ
    rw [hlam _ (FU ξ 0 0 (by rw [abs_of_pos h0]; exact hξ) hε0 hε0), hchartK]
    simp only [mul_zero]
    exact (hsign ξ h0 (hξ.trans hεξ₁)).1
  have Kneg : ∀ ξ, -ε ≤ ξ → ξ < 0 → ReducedShadow.lam3 ΦE (chartK ξ 0 0) < 0 := by
    intro ξ h1 h0
    rw [hlam _ (FU ξ 0 0 (by rw [abs_of_neg h0]; linarith only [h1]) hε0 hε0), hchartK]
    simp only [mul_zero]
    have := (hsign (-ξ) (by linarith only [h0]) (by linarith only [h1, hεξ₁])).2
    rwa [neg_neg] at this
  have Klip : ∀ ξ x y, |ξ| ≤ ε → |x| ≤ ε → |y| ≤ ε →
      |ReducedShadow.lam3 ΦE (chartK ξ x y) - ReducedShadow.lam3 ΦE (chartK ξ 0 0)|
        ≤ LΛ * (|x| + |y|) := by
    intro ξ x y hξ hx hy
    rw [hlam _ (FU ξ x y hξ hx hy), hlam _ (FU ξ 0 0 hξ hε0 hε0), hchartK]
    simp only [mul_zero]
    have := hsl ξ x (σ * y) (hξ.trans hεη) (hx.trans hεη) (by rw [hσy]; exact hy.trans hεη)
    rwa [hσy] at this
  have Kbend : ∀ ξ x y, |ξ| ≤ ε → |x| ≤ ε → |y| ≤ ε →
      ‖EulerBendingNative.bendP (State.ofVec (chartK ξ x y)) - (x : ℂ) * Z₀‖ ≤ Cz * (|ξ| * |x| + |y| + x ^ 2) := by
    intro ξ x y hξ hx hy
    rw [← bzL_apply, hchartK]
    have := hbend ξ x (σ * y) (hξ.trans hεη) (hx.trans hεη) (by rw [hσy]; exact hy.trans hεη)
    rwa [hσy] at this
  have KgB : ContinuousOn (fun p : ℝ × ℝ × ℝ => |wfun Qf Pf Θ f (b₀ + p.1 • d) cy|)
      (ReducedShadow.pbox ε ε ε) :=
    hgc.abs.comp continuous_fst.continuousOn fun p hp =>
      abs_le.mp ((hp.1 : |p.1| ≤ ε).trans hεη)
  have Kell : ∀ ξ x y, |ξ| ≤ ε → |x| ≤ ε → |y| ≤ ε →
      abs ((State.ofVec (chartK ξ x y)).ell - y * |wfun Qf Pf Θ f (b₀ + ξ • d) cy|)
        ≤ Cl * (x ^ 2 + y ^ 2) := by
    intro ξ x y hξ hx hy
    rw [← ellF_eq, ← hσg ξ (hξ.trans hεη), hchartK]
    have := hell ξ x (σ * y) (hξ.trans hεη) (hx.trans hεη) (by rw [hσy]; exact hy.trans hεη)
    rw [hσy2] at this
    have e1 : y * (σ * wfun Qf Pf Θ f (b₀ + ξ • d) cy)
        = σ * y * wfun Qf Pf Θ f (b₀ + ξ • d) cy := by ring
    rw [e1]
    exact this
  let K : ReducedShadow.ChartData ℓE ρE ΦE :=
    ⟨chartK, ε, ε, ε, hε, hε, hε, Kcont, Kadm, LΛ, hLΛ, Kpos, Kneg, Klip, Z₀, hZ₀, Cz, hCz,
      Kbend, fun ξ _ _ => |wfun Qf Pf Θ f (b₀ + ξ • d) cy|, |g0| / 2,
      half_pos (abs_pos.mpr hwy0), KgB,
      fun ξ x y hξ _ _ => (hgb ξ (hξ.trans hεη)).1, Cl, hCl, Kell, Γ0 / 2, half_pos hGb, FΓ⟩
  -- (S3) the physical solutions
  have hb01 : b0 ≤ 1 := by
    have h1 := b0_sq
    have h2 := b0_pos
    nlinarith only [h1, h2]
  have hbδall : ∀ ξ x y : ℝ, |ξ| ≤ ε → |x| ≤ ε → |y| ≤ ε →
      ‖adPoint Qf Pf Θ f b₀ d cx cy ξ x (σ * y) - b₀‖ ≤ δ'' := by
    intro ξ x y hξ' hx' hy'
    obtain ⟨b, hbd⟩ : ∃ b, b = adPoint Qf Pf Θ f b₀ d cx cy ξ x (σ * y) := ⟨_, rfl⟩
    rw [← hbd]
    have hρ1 : |rhoF Qf Pf Θ f b₀ d cx cy ξ| ≤ 1 := by
      have h1 := hρb ξ (hξ'.trans hεη)
      have h2 : Cρ * |ξ| ≤ Cρ * ε := mul_le_mul_of_nonneg_left hξ' hCρ
      linarith only [h1, h2, hερ]
    have hbn : ‖b - b₀‖ ≤ 2 * |ξ| + (|x| + |y|) * N := by
      have h := adPoint_norm (Qf := Qf) (Pf := Pf) (Θ := Θ) (b₀ := b₀) (cx := cx) (cy := cy)
        (ξ := ξ) (x := x) (y := σ * y) he1 hf1 (by rw [← hdd]; exact hρ1)
      rw [← hdd, ← hbd, hσy, ← hNd] at h
      exact h
    have h1 : (|x| + |y|) * N ≤ (2 * ε) * N :=
      mul_le_mul_of_nonneg_right (by linarith only [hx', hy']) hN
    have h0 : 0 ≤ ε * N := mul_nonneg hε.le hN
    linarith only [hbn, h1, hεδ, hξ', hε, h0]
  have hρ' : ContinuousOn (fun w : ℝ × ℝ × ℝ => rhoF Qf Pf Θ f b₀ d cx cy w.1)
      (ReducedShadow.pbox ε ε ε) :=
    hρc.comp continuous_fst.continuousOn fun w hw =>
      abs_le.mp ((hw.1 : |w.1| ≤ ε).trans hεη)
  have hbP : ContinuousOn
      (fun w : ℝ × ℝ × ℝ => adPoint Qf Pf Θ f b₀ d cx cy w.1 w.2.1 (σ * w.2.2))
      (ReducedShadow.pbox ε ε ε) := by
    refine continuousOn_pi.mpr fun k => ?_
    simp only [adPoint, Pi.add_apply, Pi.smul_apply]
    first
      | fun_prop
      | exact (continuousOn_const.add (continuous_fst.continuousOn.smul continuousOn_const)).add
          ((continuous_snd.fst.continuousOn.smul
            ((continuousOn_const.add (hρ'.mul continuousOn_const)).smul continuousOn_const)).add
            ((continuousOn_const.mul continuous_snd.snd.continuousOn).smul continuousOn_const))
  have hΦ : ContinuousOn (fun b : Fin 3 → Pt => (Qf b Θ, fun i => -Pf b Θ i))
      (closedBall b₀ δ'') := by
    have hL : LipschitzOnWith (Real.toNNReal C)
        (fun b : Fin 3 → Pt => (Qf b Θ, fun i => -Pf b Θ i)) (closedBall b₀ δ'') := by
      refine LipschitzOnWith.of_dist_le_mul fun b hb b' hb' => ?_
      have hb1 : ‖b - b₀‖ ≤ δ'' := by rw [← dist_eq_norm]; exact hb
      have hb1' : ‖b' - b₀‖ ≤ δ'' := by rw [← dist_eq_norm]; exact hb'
      have h := hF''.2.2.1 b' b hb1' hb1 Θ ⟨hΘ, le_rfl⟩
      rw [Real.coe_toNNReal _ hC, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
      have e : (fun i => -Pf b Θ i) - (fun i => -Pf b' Θ i) = -(Pf b Θ - Pf b' Θ) := by
        funext i; simp only [Pi.sub_apply, Pi.neg_apply]; abel
      rw [e, norm_neg]
      exact max_le (by linarith [norm_nonneg (Pf b Θ - Pf b' Θ)])
        (by linarith [norm_nonneg (Qf b Θ - Qf b' Θ)])
    exact hL.continuousOn
  refine ⟨K, Θ' - Θ, by linarith only [hΘΘ'], cZ, hcZ, 2 * C * (2 + N), by positivity,
    fun w => (Qf (adPoint Qf Pf Θ f b₀ d cx cy w.1 w.2.1 (σ * w.2.2)) Θ,
      fun i => -Pf (adPoint Qf Pf Θ f b₀ d cx cy w.1 w.2.1 (σ * w.2.2)) Θ i), ?_,
    fun ξ x y hξ hx hy => ?_⟩
  · exact hΦ.comp hbP fun w hw => by
      rw [mem_closedBall, dist_eq_norm]
      exact hbδall w.1 w.2.1 w.2.2 hw.1 hw.2.1 hw.2.2
  have hξ' : |ξ| ≤ ε := hξ
  have hx' : |x| ≤ ε := hx
  have hy' : |y| ≤ ε := hy
  obtain ⟨b, hbd⟩ : ∃ b, b = adPoint Qf Pf Θ f b₀ d cx cy ξ x (σ * y) := ⟨_, rfl⟩
  have hρ1 : |rhoF Qf Pf Θ f b₀ d cx cy ξ| ≤ 1 := by
    have h1 := hρb ξ (hξ'.trans hεη)
    have h2 : Cρ * |ξ| ≤ Cρ * ε := mul_le_mul_of_nonneg_left hξ' hCρ
    linarith only [h1, h2, hερ]
  have hbn : ‖b - b₀‖ ≤ 2 * |ξ| + (|x| + |y|) * N := by
    have h := adPoint_norm (Qf := Qf) (Pf := Pf) (Θ := Θ) (b₀ := b₀) (cx := cx) (cy := cy)
      (ξ := ξ) (x := x) (y := σ * y) he1 hf1 (by rw [← hdd]; exact hρ1)
    rw [← hdd, ← hbd, hσy, ← hNd] at h
    exact h
  have hbδ : ‖b - b₀‖ ≤ δ'' := by
    have h1 : (|x| + |y|) * N ≤ (2 * ε) * N :=
      mul_le_mul_of_nonneg_right (by linarith only [hx', hy']) hN
    have h0 : 0 ≤ ε * N := mul_nonneg hε.le hN
    linarith only [hbn, h1, hεδ, hξ', hε, h0]
  have hb0 : b 0 + b 1 + b 2 = 0 := by
    rw [hbd, hb₀d, hdd]; exact adPoint_sum Qf Pf Θ f e hβs hcx hcy ξ x (σ * y)
  obtain ⟨-, -, M2, -, -, -, M6⟩ := hF''.2.1 b hbδ
  obtain ⟨hs1, hs2⟩ := member_sums hΘ hα hF'' hbδ hb0 Θ le_rfl
  have hJ : jacobiZ₁ (fun t => Qf b (Θ - t)) 0 = jacobiZ₁ (Qf b) Θ ∧
      jacobiZ₂ (fun t => Qf b (Θ - t)) 0 = jacobiZ₂ (Qf b) Θ ∧
      jacobiZ₁ (fun t i => -Pf b (Θ - t) i) 0 = jacobiZ₁ (fun u i => -Pf b u i) Θ ∧
      jacobiZ₂ (fun t i => -Pf b (Θ - t) i) 0 = jacobiZ₂ (fun u i => -Pf b u i) Θ := by
    unfold jacobiZ₁ jacobiZ₂
    simp only [sub_zero, and_self]
  have hΘt : Tendsto (fun t : ℝ => Θ - t) atTop atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop Θ tendsto_neg_atTop_atBot
  refine ⟨fun t => Qf b (Θ - t), fun t i => -Pf b (Θ - t) i,
    newtonOn_rev (hext b (hbδ.trans hδ''δ)), ?_, ?_, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sub_zero]; exact hs1
  · simp only [sub_zero]; rw [← neg_add, ← neg_add, hs2, neg_zero]
  · exact ((tendsto_pi_nhds.1 M2 i).comp hΘt).neg
  · show GlobalGluing.redVec _ _ 0 = chartK ξ x y
    rw [hchartK]
    show _ = chart Qf Pf Θ (adPoint Qf Pf Θ f b₀ d cx cy ξ x (σ * y))
    rw [← hbd]
    unfold GlobalGluing.redVec chart revState
    rw [hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2]
  · rw [hJ.1]
    have hq : (cZ : ℂ) = jacobiZ₁ q Θ := by rw [hZq, he, mul_one]
    rw [hq]
    unfold jacobiZ₁
    have e1 : (b0 : ℂ) * (toC (Qf b Θ 2) - toC (Qf b Θ 0)) - b0 * (toC (q Θ 2) - toC (q Θ 0))
        = b0 * (toC ((Qf b Θ - q Θ) 2 - (Qf b Θ - q Θ) 0)) := by
      simp only [Pi.sub_apply, map_sub]; ring
    rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos b0_pos, abs_toC]
    have h1 := norm_coord_sub_le (Qf b Θ - q Θ) 0 2
    have h2 := (M6 Θ ⟨hΘ, le_rfl⟩).1
    have h3 : C * ‖b - b₀‖ ≤ C * (2 * |ξ| + (|x| + |y|) * N) := mul_le_mul_of_nonneg_left hbn hC
    have h4 : b0 * ‖(Qf b Θ - q Θ) 2 - (Qf b Θ - q Θ) 0‖ ≤ ‖(Qf b Θ - q Θ) 2 - (Qf b Θ - q Θ) 0‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hb01
    have h5 : C * (2 * |ξ| + (|x| + |y|) * N) * 2 ≤ 2 * C * (2 + N) * (|ξ| + |x| + |y|) := by
      have := abs_nonneg ξ
      have := abs_nonneg x
      have := abs_nonneg y
      have h6 : 0 ≤ C * N * |ξ| := by positivity
      have h7 : 0 ≤ C * (|x| + |y|) := by positivity
      linarith only [h6, h7]
    linarith only [h1, h2, h3, h4, h5]
  · rw [hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2]
    exact member_energy he1 hΘ hr hκ hR0 hα hF'' hbδ hb0
  · rw [hbd]
    simp only [sub_zero]

end

end CollinearScattering.BeamSide
