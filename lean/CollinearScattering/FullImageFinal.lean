import CollinearScattering.ScatterSymmetry
import CollinearScattering.TangentSpine
import CollinearScattering.Orderings

/-!
# The final assembly of the full image

`FullImage.fullImage_of : FullImageAssembly`. The target for `G`, common mass `μ` and a centred
collinear beam is reduced to `G = 1`, unit masses (`scatters_of_unit`) and to the labelling with
the middle velocity on body 1 (`exists_perm_middle`). For an outcome `b`, Statement E
(`FullImageSpine.lean`) gives a good ejection with limiting configuration a rotation of
`lagrange0` or of its mirror image; in the mirror case the reflection in the line of the beam is
applied. Small members give a similar copy of the ejection strictly inside the box with third box
coordinate near `-√6`; it is good, hence
regular (Statement R of `TangentSpine.lean`), and Statement S of the same file gives scattering to
the scaled outcome.
-/

open Filter Topology Set

namespace CollinearScattering.FullImage

open CollinearScattering.EjectionFamily Reduced CollinearScattering.ScatterSymmetry

/-- Facts on the box: the centre is strictly inside, and near the centre the third box
coordinate is nonzero. -/
theorem lbox_facts {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hB : LBox ℓL LL ρL ΦL ΨL) :
    ℓL * ρL / LagrangeFrame.bL < ρL ∧
      ∃ ε > 0, ∀ s : LagrangeFrame.E3, ‖s‖ < ε → boxPt ΨL s 2 ≠ 0 := by
  have hρ := hB.hρ
  have hℓ := hB.hℓ
  have hgap := hB.gapb
  have hb : 0 < LagrangeFrame.bL := by linarith
  have hin : ℓL * ρL / LagrangeFrame.bL < ρL := by
    rw [div_lt_iff₀ hb]
    have : ℓL < LagrangeFrame.bL := by linarith
    rw [mul_comm ρL]
    exact mul_lt_mul_of_pos_right this hρ
  refine ⟨hin, ?_⟩
  set δ := ρL - ℓL * ρL / LagrangeFrame.bL with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hΨ : Tendsto ΨL (𝓝 0) (𝓝 0) := by
    have hlim : Tendsto (fun y : LagrangeFrame.E3 => LL * ‖y‖) (𝓝 0) (𝓝 0) := by
      have := (tendsto_norm_zero (E := LagrangeFrame.E3)).const_mul LL
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Metric.ball_mem_nhds (0 : LagrangeFrame.E3) hδpos] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have h1 := hB.Ψlip y 0 (by rw [hδ] at hy; linarith) (by rw [norm_zero]; linarith)
    rw [hB.Ψzero, sub_zero, sub_zero] at h1
    exact h1
  have hT : Tendsto (fun s : LagrangeFrame.E3 =>
      (Lminus.toVec + LagrangeFrame.frame.symm (ΨL s, s)) 2) (𝓝 0)
      (𝓝 ((Lminus.toVec + LagrangeFrame.frame.symm ((0 : LagrangeFrame.E3), (0 : LagrangeFrame.E3))) 2)) := by
    have h1 : Tendsto (fun s : LagrangeFrame.E3 => (ΨL s, s)) (𝓝 0)
        (𝓝 ((0 : LagrangeFrame.E3), (0 : LagrangeFrame.E3))) :=
      hΨ.prodMk_nhds tendsto_id
    have h2 := (LagrangeFrame.frame.symm.continuous.tendsto _).comp h1
    have h3 := (tendsto_const_nhds (x := Lminus.toVec)).add h2
    exact ((continuous_apply 2).tendsto _).comp h3
  have hval : (Lminus.toVec + LagrangeFrame.frame.symm ((0 : LagrangeFrame.E3),
      (0 : LagrangeFrame.E3))) 2 = -√6 := by
    rw [Prod.mk_zero_zero, map_zero, add_zero]
    rfl
  have hne : (Lminus.toVec + LagrangeFrame.frame.symm ((0 : LagrangeFrame.E3),
      (0 : LagrangeFrame.E3))) 2 ≠ 0 := by
    rw [hval]
    have : 0 < √6 := Real.sqrt_pos.2 (by norm_num)
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hT.eventually_ne hne)
  refine ⟨ε, hε, fun s hs => ?_⟩
  exact @hball s (by rwa [dist_zero_right])

/-- The unit case for a good ejection through a rotation of `lagrange0`. -/
theorem unit_rot (hSM : SmallMemberStatement) (hR : RegularStatement)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} (hB : LBox ℓL LL ρL ΦL ΨL)
    (hmatch : ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 → Function.Injective v → ∑ i, v i = 0 →
      MiddleIsSecond v →
      ∀ (s₀ : LagrangeFrame.E3) (χ₀ : ℝ) (q p : ℝ → Fin 3 → Pt), IsMember ΨL s₀ χ₀ q p →
        ‖s₀‖ + ℓL * ρL / LagrangeFrame.bL < ρL → RegularAt ΨL s₀ χ₀ →
        Out ΨL s₀ χ₀ ∈ EnergySphere (fun _ => 1) (fun i => v i • e) →
        Scatters 1 (fun _ => 1) (fun i => v i • e) (Out ΨL s₀ χ₀))
    {e : Pt} {v : Fin 3 → ℝ} (he : e ≠ 0) (hv : Function.Injective v) (hsv : ∑ i, v i = 0)
    (hmid : MiddleIsSecond v) {b : Fin 3 → Pt}
    (hb : b ∈ EnergySphere (fun _ => (1 : ℝ)) (fun i => v i • e))
    {q p : ℝ → Fin 3 → Pt} {ψ : ℝ}
    (hg : IsGoodEjection 1 (fun _ => 1) q p (fun i => rot ψ (lagrange0 i)) b) :
    Scatters 1 (fun _ => 1) (fun i => v i • e) b := by
  have hsum : ∑ i, b i = 0 := by simpa using hb.1
  have hdist := hb.2.2
  obtain ⟨hin, ε0, hε0, hbox⟩ := lbox_facts hB
  have hε : 0 < min ε0 (ρL - ℓL * ρL / LagrangeFrame.bL) := lt_min hε0 (by linarith)
  obtain ⟨s, χ, μ, hμ, hs, hmem, hout⟩ := hSM hg.ejection hsum hdist hB _ hε
  have hs1 : ‖s‖ < ε0 := lt_of_lt_of_le hs (min_le_left _ _)
  have hs2 : ‖s‖ + ℓL * ρL / LagrangeFrame.bL < ρL := by
    have := lt_of_lt_of_le hs (min_le_right _ _)
    linarith
  have hsim := IsGoodEjection.similarity hμ hg
  have hgEj := IsGoodEjection.congr_pos hsim (Ej_spec hmem).2
  have hreg := hR hB s χ _ _ _ _ hmem hs2 (hbox s hs1) hgEj
  have hμi : 0 < μ⁻¹ := inv_pos.2 hμ
  have hES : Out ΨL s χ ∈ EnergySphere (fun _ => (1 : ℝ)) (fun i => (μ⁻¹ * v i) • e) := by
    rw [hout]
    have := (mem_energySphere_smul_iff hμi.ne').1 hb
    simpa only [smul_smul] using this
  have hinj : Function.Injective (fun i => μ⁻¹ * v i) :=
    fun i j h => hv (mul_left_cancel₀ hμi.ne' h)
  have hsum' : ∑ i, μ⁻¹ * v i = 0 := by rw [← Finset.mul_sum, hsv, mul_zero]
  have hsc := hmatch e _ he hinj hsum' (hmid.pos_mul hμi) s χ _ _ hmem hs2 hreg hES
  rw [hout] at hsc
  exact (scatters_velScale_iff hμi).2 (by simpa only [smul_smul] using hsc)

/-- The unit case. -/
theorem unit_case (hE : GoodEjectionStatement) (hSM : SmallMemberStatement)
    (hR : RegularStatement)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} (hB : LBox ℓL LL ρL ΦL ΨL)
    (hmatch : ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 → Function.Injective v → ∑ i, v i = 0 →
      MiddleIsSecond v →
      ∀ (s₀ : LagrangeFrame.E3) (χ₀ : ℝ) (q p : ℝ → Fin 3 → Pt), IsMember ΨL s₀ χ₀ q p →
        ‖s₀‖ + ℓL * ρL / LagrangeFrame.bL < ρL → RegularAt ΨL s₀ χ₀ →
        Out ΨL s₀ χ₀ ∈ EnergySphere (fun _ => 1) (fun i => v i • e) →
        Scatters 1 (fun _ => 1) (fun i => v i • e) (Out ΨL s₀ χ₀))
    {e : Pt} {v : Fin 3 → ℝ} (he : e ≠ 0) (hv : Function.Injective v) (hsv : ∑ i, v i = 0)
    (hmid : MiddleIsSecond v) {b : Fin 3 → Pt}
    (hb : b ∈ EnergySphere (fun _ => (1 : ℝ)) (fun i => v i • e)) :
    Scatters 1 (fun _ => 1) (fun i => v i • e) b := by
  have hsum : ∑ i, b i = 0 := by simpa using hb.1
  obtain ⟨q, p, L, hg, ψ, hL | hL⟩ := hE b hsum hb.2.2
  · subst hL
    exact unit_rot hSM hR hB hmatch he hv hsv hmid hb hg
  · subst hL
    obtain ⟨φ, hφ, hmap⟩ := mirror_lagrange e
    have hg' := IsGoodEjection.reflect hg φ
    rw [hmap ψ] at hg'
    have hb' := (mem_energySphere_mirT_iff φ).1 hb
    rw [mirT_smul_fix hφ] at hb'
    have h1 := unit_rot hSM hR hB hmatch he hv hsv hmid hb' hg'
    have h2 := (scatters_mirT_iff φ).1 h1
    rw [mirT_smul_fix hφ] at h2
    simpa only [mirT_mirT] using h2

/-- **The final assembly.** -/
theorem fullImage_of : FullImageAssembly := by
  intro hE hSM hR hS hDL hDE hchains G μ hG hμ a hsa hcol b hb
  obtain ⟨ℓL, LL, ρL, ΦL, ΨL, hB, hmatch⟩ := hS hDL hDE hchains
  obtain ⟨e, v, he, hv, ha⟩ := hcol
  have haf : a = fun i => v i • e := funext ha
  subst haf
  have hsv : ∑ i, v i = 0 := by
    have h1 : ∑ i, (μ * v i) • e = 0 := by simpa only [smul_smul] using hsa
    rw [← Finset.sum_smul, ← Finset.mul_sum, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact (mul_eq_zero.1 h1).resolve_left hμ.ne'
    · exact absurd h1 he
  obtain ⟨hl, hl3⟩ := unitScale_spec hG hμ
  set l := (G * μ) ^ (-(1 / 3 : ℝ)) with hldef
  have hv' : Function.Injective (fun i => l * v i) :=
    fun i j h => hv (mul_left_cancel₀ hl.ne' h)
  obtain ⟨σ, hσ⟩ := exists_perm_middle hv'
  have hinj : Function.Injective ((fun i => l * v i) ∘ σ) := hv'.comp σ.injective
  have hsum : ∑ i, ((fun i => l * v i) ∘ σ) i = 0 := by
    have e1 : ∑ i, ((fun i => l * v i) ∘ σ) i = ∑ i, l * v i := Equiv.sum_comp σ (fun i => l * v i)
    rw [e1, ← Finset.mul_sum, hsv, mul_zero]
  have ha' : (fun i => l • (v i • e)) ∘ σ =
      fun i => ((fun i => l * v i) ∘ σ) i • e := by
    funext i
    simp only [Function.comp, smul_smul]
  show Scatters G (fun _ => μ) (fun i => v i • e) b
  apply scatters_of_unit hl hl3
  rw [scatters_relabel_iff σ, ha']
  have hb1 := (mem_energySphere_relabel_iff σ _ _).1
    ((mem_energySphere_unit_iff hμ.ne' hl.ne').1 hb)
  rw [ha'] at hb1
  exact unit_case hE hSM hR hB hmatch he hinj hsum hσ hb1


end CollinearScattering.FullImage
