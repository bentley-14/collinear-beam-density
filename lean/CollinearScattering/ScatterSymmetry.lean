import CollinearScattering.RayNotOnLineAux
import CollinearScattering.BeamRescale
import CollinearScattering.OpenImage
import CollinearScattering.InputReductions
import CollinearScattering.Rescale
import CollinearScattering.EjectionFamily
import CollinearScattering.FullImageSpine

/-!
# Symmetries of the scattering relation and of good ejections

Used by the final assembly `FullImageFinal.lean`.

1. Relabelling (equal masses): `scatters_relabel_iff`, `mem_energySphere_relabel_iff`.
2. Scaling of velocities by `l > 0` (positions by `l⁻²`, time by `l⁻³`): `IsSolution.velScale`,
   `scatters_velScale_iff`, `mem_energySphere_smul_iff`.
3. Reduction to `G = 1` and unit masses with `l = (G μ) ^ (-1/3)`: `scatters_of_unit`,
   `mem_energySphere_unit_iff`, `mem_energySphere_const_iff`.
4. The reflection `mirT φ z = rot φ (conj z)` (the reflection in a line through the origin;
   `exists_mirT_fix` chooses the line through a given `e`): `scatters_mirT_iff`,
   `mem_energySphere_mirT_iff`, `mirT_smul_fix`.
5. The reflection turns the mirror Lagrange shape into a rotation of `lagrange0`:
   `mirT_rot_conj`, `mirror_lagrange`.
6. Good ejections are preserved by the similarity of `SmallMemberStatement`
   (`IsGoodEjection.similarity`), by `mirT` (`IsGoodEjection.mirT`), and by agreement for
   positive time (`IsGoodEjection.congr_pos`).
-/

open Filter Topology Set

namespace CollinearScattering.ScatterSymmetry

open CollinearScattering.FullImage CollinearScattering.RayAngularMomentum

/-! ## 1. Relabelling -/

theorem scatters_relabel_iff {G μ : ℝ} (σ : Equiv.Perm (Fin 3)) (a b : Fin 3 → Pt) :
    Scatters G (fun _ => μ) a b ↔ Scatters G (fun _ => μ) (a ∘ σ) (b ∘ σ) := by
  constructor
  · intro h
    have e1 : a = (a ∘ σ) ∘ σ.symm := by funext i; simp
    have e2 : b = (b ∘ σ) ∘ σ.symm := by funext i; simp
    rw [e1, e2] at h
    exact Scatters.relabel (m := fun _ => μ) σ.symm h
  · intro h
    exact Scatters.relabel (m := fun _ => μ) σ h

theorem mem_energySphere_relabel_iff {μ : ℝ} (σ : Equiv.Perm (Fin 3)) (a b : Fin 3 → Pt) :
    b ∈ EnergySphere (fun _ => μ) a ↔ b ∘ σ ∈ EnergySphere (fun _ => μ) (a ∘ σ) :=
  (mem_energySphere_relabel (m := fun _ => μ) σ a b).symm

/-! ## 2. Scaling of velocities -/

lemma hasDerivAt_pos_scale {f : ℝ → Pt} {f' : Pt} {l t : ℝ} (hl : 0 < l)
    (hf : HasDerivAt f f' (l ^ 3 * t)) :
    HasDerivAt (fun s => (l ^ 2)⁻¹ • f (l ^ 3 * s)) (l • f') t := by
  have h1 := hf.scomp t ((hasDerivAt_id t).const_mul (l ^ 3))
  have h2 := h1.const_smul ((l ^ 2)⁻¹)
  have e : (l ^ 2)⁻¹ • (l ^ 3 * 1) • f' = l • f' := by
    rw [smul_smul]
    congr 1
    rw [mul_one, show l ^ 3 = l ^ 2 * l by ring, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 hl.ne'), one_mul]
  rw [e] at h2
  exact h2

lemma hasDerivAt_vel_scale {f : ℝ → Pt} {f' : Pt} {l t : ℝ}
    (hf : HasDerivAt f f' (l ^ 3 * t)) :
    HasDerivAt (fun s => l • f (l ^ 3 * s)) ((l ^ 4) • f') t := by
  have h1 := hf.scomp t ((hasDerivAt_id t).const_mul (l ^ 3))
  have h2 := h1.const_smul l
  have e : l • (l ^ 3 * 1) • f' = (l ^ 4) • f' := by
    rw [smul_smul]
    congr 1
    ring
  rw [e] at h2
  exact h2

lemma accel_inv_sq {G : ℝ} {m : Fin 3 → ℝ} {l : ℝ} (hl : 0 < l) (x : Fin 3 → Pt) (i : Fin 3) :
    accel G m (fun j => (l ^ 2)⁻¹ • x j) i = (l ^ 4) • accel G m x i := by
  rw [accel_smul G m x i (inv_pos.2 (pow_pos hl 2)), inv_pow, inv_inv, ← pow_mul]

theorem IsSolution.velScale {G : ℝ} {m : Fin 3 → ℝ} {q p : ℝ → Fin 3 → Pt} {l : ℝ}
    (hl : 0 < l) (h : IsSolution G m q p) :
    IsSolution G m (fun t i => (l ^ 2)⁻¹ • q (l ^ 3 * t) i) (fun t i => l • p (l ^ 3 * t) i) := by
  refine ⟨fun t i j hij hEq => ?_, fun t i => ?_, fun t i => ?_⟩
  · exact h.collisionFree _ i j hij
      (smul_right_injective Pt (inv_ne_zero (pow_ne_zero 2 hl.ne')) hEq)
  · exact hasDerivAt_pos_scale hl (h.velocity _ i)
  · have h1 := hasDerivAt_vel_scale (l := l) (h.newton (l ^ 3 * t) i)
    show HasDerivAt _ (accel G m (fun j => (l ^ 2)⁻¹ • q (l ^ 3 * t) j) i) t
    rw [accel_inv_sq hl]
    exact h1

theorem Scatters.velScale {G : ℝ} {m : Fin 3 → ℝ} {a b : Fin 3 → Pt} {l : ℝ} (hl : 0 < l)
    (h : Scatters G m a b) : Scatters G m (fun i => l • a i) (fun i => l • b i) := by
  obtain ⟨q, p, hsol, hpast, hfut⟩ := h
  refine ⟨_, _, IsSolution.velScale hl hsol, fun i => ?_, fun i => ?_⟩
  · exact ((hpast i).comp (tendsto_id.const_mul_atBot (pow_pos hl 3))).const_smul l
  · exact ((hfut i).comp (tendsto_id.const_mul_atTop (pow_pos hl 3))).const_smul l

theorem scatters_velScale_iff {G : ℝ} {m : Fin 3 → ℝ} {a b : Fin 3 → Pt} {l : ℝ} (hl : 0 < l) :
    Scatters G m a b ↔ Scatters G m (fun i => l • a i) (fun i => l • b i) := by
  refine ⟨fun h => Scatters.velScale hl h, fun h => ?_⟩
  have h2 := Scatters.velScale (inv_pos.2 hl) h
  simpa only [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] using h2

lemma sum_norm_smul (m : Fin 3 → ℝ) (l : ℝ) (b : Fin 3 → Pt) :
    ∑ i, m i * ‖l • b i‖ ^ 2 = l ^ 2 * ∑ i, m i * ‖b i‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma mem_energySphere_smul {m : Fin 3 → ℝ} {a b : Fin 3 → Pt} {l : ℝ} (hl : l ≠ 0)
    (hb : b ∈ EnergySphere m a) :
    (fun i => l • b i) ∈ EnergySphere m (fun i => l • a i) := by
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨?_, ?_, fun i j hij he => h3 i j hij (smul_right_injective Pt hl he)⟩
  · simp only [smul_comm (m _) l]
    rw [← Finset.smul_sum, h1, smul_zero]
  · beta_reduce
    rw [sum_norm_smul, sum_norm_smul, h2]

theorem mem_energySphere_smul_iff {m : Fin 3 → ℝ} {a b : Fin 3 → Pt} {l : ℝ} (hl : l ≠ 0) :
    b ∈ EnergySphere m a ↔ (fun i => l • b i) ∈ EnergySphere m (fun i => l • a i) := by
  refine ⟨mem_energySphere_smul hl, fun h => ?_⟩
  have h2 := mem_energySphere_smul (inv_ne_zero hl) h
  simpa only [smul_smul, inv_mul_cancel₀ hl, one_smul] using h2

/-! ## 3. Reduction to `G = 1` and unit masses -/

theorem mem_energySphere_const_iff {μ : ℝ} (hμ : μ ≠ 0) {a b : Fin 3 → Pt} :
    b ∈ EnergySphere (fun _ => μ) a ↔ b ∈ EnergySphere (fun _ => (1 : ℝ)) a := by
  simp only [EnergySphere, mem_setOf_eq, ← Finset.smul_sum, ← Finset.mul_sum, one_smul, one_mul,
    smul_eq_zero, hμ, false_or, mul_right_inj' hμ]

/-- With `l ^ 3 * (G * μ) = 1`, scattering of `l • a` to `l • b` for `G = 1` and unit masses gives
scattering of `a` to `b` for `G` and equal masses `μ`. -/
theorem scatters_of_unit {G μ l : ℝ} (hl : 0 < l) (hl3 : l ^ 3 * (G * μ) = 1)
    {a b : Fin 3 → Pt}
    (h : Scatters 1 (fun _ => 1) (fun i => l • a i) (fun i => l • b i)) :
    Scatters G (fun _ => μ) a b := by
  obtain ⟨Q, P, hsol, hpast, hfut⟩ := h
  refine ⟨_, _, hsol.ofUnit hl hl3, fun i => ?_, fun i => ?_⟩
  · simpa only [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] using (hpast i).const_smul l⁻¹
  · simpa only [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] using (hfut i).const_smul l⁻¹

theorem mem_energySphere_unit_iff {μ l : ℝ} (hμ : μ ≠ 0) (hl : l ≠ 0) {a b : Fin 3 → Pt} :
    b ∈ EnergySphere (fun _ => μ) a ↔
      (fun i => l • b i) ∈ EnergySphere (fun _ => (1 : ℝ)) (fun i => l • a i) :=
  (mem_energySphere_const_iff hμ).trans (mem_energySphere_smul_iff hl)

/-! ## 4. The reflection `mirT φ` -/

lemma pt_ext {u v : Pt} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v :=
  PiLp.ext fun i => by fin_cases i; exacts [h0, h1]

lemma conj_apply0 (z : Pt) : conj z 0 = z 0 := by simp [conj]
lemma conj_apply1 (z : Pt) : conj z 1 = -z 1 := by simp [conj]

lemma rot_apply0 (θ : ℝ) (z : Pt) : rot θ z 0 = Real.cos θ * z 0 - Real.sin θ * z 1 := by
  simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perp_zero_apply]
  ring

lemma rot_apply1 (θ : ℝ) (z : Pt) : rot θ z 1 = Real.cos θ * z 1 + Real.sin θ * z 0 := by
  simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perp_one_apply]

lemma conj_add (z w : Pt) : conj (z + w) = conj z + conj w :=
  pt_ext (by simp only [conj_apply0, PiLp.add_apply])
    (by simp only [conj_apply1, PiLp.add_apply]; ring)

lemma conj_smul (c : ℝ) (z : Pt) : conj (c • z) = c • conj z :=
  pt_ext (by simp only [conj_apply0, PiLp.smul_apply, smul_eq_mul])
    (by simp only [conj_apply1, PiLp.smul_apply, smul_eq_mul]; ring)

lemma norm_conj (z : Pt) : ‖conj z‖ = ‖z‖ := by
  have h : ‖conj z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [pt_norm_sq, pt_norm_sq, conj_apply0, conj_apply1]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

lemma conj_conj (z : Pt) : conj (conj z) = z :=
  pt_ext (by rw [conj_apply0, conj_apply0]) (by rw [conj_apply1, conj_apply1, neg_neg])

lemma conj_rot (ψ : ℝ) (z : Pt) : conj (rot ψ z) = rot (-ψ) (conj z) :=
  pt_ext (by simp only [conj_apply0, conj_apply1, rot_apply0, Real.cos_neg, Real.sin_neg]; ring)
    (by simp only [conj_apply0, conj_apply1, rot_apply1, Real.cos_neg, Real.sin_neg]; ring)

lemma rot_zero_angle (z : Pt) : rot 0 z = z :=
  pt_ext (by rw [rot_apply0, Real.cos_zero, Real.sin_zero]; ring)
    (by rw [rot_apply1, Real.cos_zero, Real.sin_zero]; ring)

lemma cross_conj (u v : Pt) : cross (conj u) (conj v) = -cross u v := by
  unfold cross
  rw [ShapeLimit.inner_perp_eq, ShapeLimit.inner_perp_eq, conj_apply0, conj_apply1, conj_apply0,
    conj_apply1]
  ring

lemma cross_smul (c d : ℝ) (u v : Pt) : cross (c • u) (d • v) = c * d * cross u v := by
  unfold cross
  rw [perp_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- `z ↦ rot φ (conj z)`, the reflection in a line through the origin. -/
noncomputable def mirT (φ : ℝ) : Pt →ₗᵢ[ℝ] Pt where
  toFun z := rot φ (conj z)
  map_add' z w := by rw [conj_add, rot_add]
  map_smul' c z := by rw [RingHom.id_apply, conj_smul, rot_smul]
  norm_map' z := by simp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [norm_rot, norm_conj]

lemma mirT_apply (φ : ℝ) (z : Pt) : mirT φ z = rot φ (conj z) := rfl

lemma mirT_mirT (φ : ℝ) (z : Pt) : mirT φ (mirT φ z) = z := by
  rw [mirT_apply, mirT_apply, conj_rot, conj_conj, EjectionFamily.rot_comp, add_neg_cancel,
    rot_zero_angle]

lemma cross_mirT (φ : ℝ) (u v : Pt) : cross (mirT φ u) (mirT φ v) = -cross u v := by
  rw [mirT_apply, mirT_apply]
  unfold cross
  rw [RayNotOnLine.cross_rot]
  exact cross_conj u v

/-- The reflection in the line through `e`. -/
theorem exists_mirT_fix (e : Pt) : ∃ φ : ℝ, mirT φ e = e :=
  exists_rot (norm_conj e)

theorem mirT_smul_fix {φ : ℝ} {e : Pt} (he : mirT φ e = e) (v : Fin 3 → ℝ) :
    (fun i => mirT φ (v i • e)) = fun i => v i • e := by
  funext i
  rw [map_smul, he]

lemma mirT_CL_norm (φ : ℝ) (x : Pt) : ‖(mirT φ).toContinuousLinearMap x‖ = ‖x‖ :=
  (mirT φ).norm_map x

theorem scatters_mirT_iff {G : ℝ} {m : Fin 3 → ℝ} {a b : Fin 3 → Pt} (φ : ℝ) :
    Scatters G m a b ↔ Scatters G m (fun i => mirT φ (a i)) (fun i => mirT φ (b i)) := by
  refine ⟨fun h => h.map (mirT φ).toContinuousLinearMap (mirT_CL_norm φ), fun h => ?_⟩
  have h2 := h.map (mirT φ).toContinuousLinearMap (mirT_CL_norm φ)
  simpa only [LinearIsometry.coe_toContinuousLinearMap, mirT_mirT] using h2

theorem mem_energySphere_mirT_iff {m : Fin 3 → ℝ} {a b : Fin 3 → Pt} (φ : ℝ) :
    b ∈ EnergySphere m a ↔
      (fun i => mirT φ (b i)) ∈ EnergySphere m (fun i => mirT φ (a i)) := by
  have hES : EnergySphere m (fun i => mirT φ (a i)) = EnergySphere m a := by
    simp only [EnergySphere, LinearIsometry.norm_map]
  rw [hES]
  refine ⟨energySphere_map (mirT φ), fun h => ?_⟩
  have h2 := energySphere_map (mirT φ) h
  simpa only [mirT_mirT] using h2

/-! ## 5. The mirror Lagrange shape -/

theorem mirT_rot_conj (φ ψ : ℝ) (z : Pt) : mirT φ (rot ψ (conj z)) = rot (φ - ψ) z := by
  rw [mirT_apply, conj_rot, conj_conj, EjectionFamily.rot_comp, sub_eq_add_neg]

/-- The reflection in the line through `e` carries every rotation of the mirror image of
`lagrange0` to a rotation of `lagrange0`. -/
theorem mirror_lagrange (e : Pt) : ∃ φ : ℝ, mirT φ e = e ∧ ∀ ψ : ℝ,
    (fun i => mirT φ (rot ψ (conj (lagrange0 i)))) = fun i => rot (φ - ψ) (lagrange0 i) := by
  obtain ⟨φ, hφ⟩ := exists_mirT_fix e
  exact ⟨φ, hφ, fun ψ => funext fun i => mirT_rot_conj φ ψ _⟩

/-! ## 6. Good ejections -/

theorem IsGoodEjection.reflect {G : ℝ} {m : Fin 3 → ℝ} {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt}
    (h : IsGoodEjection G m q p L b) (φ : ℝ) :
    IsGoodEjection G m (fun t i => mirT φ (q t i)) (fun t i => mirT φ (p t i))
      (fun i => mirT φ (L i)) (fun i => mirT φ (b i)) := by
  refine ⟨h.ejection.map (mirT φ), fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have e : ∑ i, m i • mirT φ (q t i) = mirT φ (∑ i, m i • q t i) := by
      rw [map_sum]
      simp only [map_smul]
    rw [e, h.centred t ht, map_zero]
  · have h1 := h.angMom t ht
    unfold FullImage.angMom at h1 ⊢
    simp only [cross_mirT, mul_neg, Finset.sum_neg_distrib, h1, neg_zero]
  · have h1 := h.triangle t ht
    unfold NonCollinear at h1 ⊢
    beta_reduce
    rw [← map_sub, ← map_sub]
    change cross (mirT φ _) (mirT φ _) ≠ 0
    rw [cross_mirT]
    exact neg_ne_zero.2 h1

lemma tendsto_cube_mul {l : ℝ} (hl : 0 < l) :
    Tendsto (fun t => l ^ 3 * t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht =>
    mul_pos (pow_pos hl 3) ht⟩
  have h0 : Tendsto (fun t : ℝ => l ^ 3 * t) (𝓝 0) (𝓝 0) := by
    have := (continuous_mul_left (l ^ 3)).tendsto (0 : ℝ)
    rwa [mul_zero] at this
  exact h0.mono_left nhdsWithin_le_nhds

theorem IsEjection.velScale {G : ℝ} {m : Fin 3 → ℝ} {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt}
    {l : ℝ} (hl : 0 < l) (h : IsEjection G m q p L b) :
    IsEjection G m (fun t i => (l ^ 2)⁻¹ • q (l ^ 3 * t) i) (fun t i => l • p (l ^ 3 * t) i) L
      (fun i => l • b i) := by
  have hc : 0 < (l ^ 2)⁻¹ := inv_pos.2 (pow_pos hl 2)
  have hpos : ∀ t, 0 < t → 0 < l ^ 3 * t := fun t ht => mul_pos (pow_pos hl 3) ht
  refine ⟨fun t ht i j hij hEq => ?_, fun t ht i => ?_, fun t ht i => ?_, fun i => ?_,
    fun i => ?_, fun i => ?_⟩
  · exact h.collisionFree _ (hpos t ht) i j hij (smul_right_injective Pt hc.ne' hEq)
  · exact hasDerivAt_pos_scale hl (h.velocity _ (hpos t ht) i)
  · have h1 := hasDerivAt_vel_scale (l := l) (h.newton (l ^ 3 * t) (hpos t ht) i)
    show HasDerivAt _ (accel G m (fun j => (l ^ 2)⁻¹ • q (l ^ 3 * t) j) i) t
    rw [accel_inv_sq hl]
    exact h1
  · simpa using ((h.collision i).comp (tendsto_cube_mul hl)).const_smul ((l ^ 2)⁻¹)
  · refine ((h.shape i).comp (tendsto_cube_mul hl)).congr fun t => ?_
    show (configSize (q (l ^ 3 * t)))⁻¹ • q (l ^ 3 * t) i =
      (configSize (fun j => (l ^ 2)⁻¹ • q (l ^ 3 * t) j))⁻¹ • (l ^ 2)⁻¹ • q (l ^ 3 * t) i
    rw [configSize_pos_smul _ hc, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne',
      mul_one]
  · exact ((h.outgoing i).comp (tendsto_id.const_mul_atTop (pow_pos hl 3))).const_smul l

theorem IsGoodEjection.velScale {G : ℝ} {m : Fin 3 → ℝ} {q p : ℝ → Fin 3 → Pt}
    {L b : Fin 3 → Pt} {l : ℝ} (hl : 0 < l) (h : IsGoodEjection G m q p L b) :
    IsGoodEjection G m (fun t i => (l ^ 2)⁻¹ • q (l ^ 3 * t) i)
      (fun t i => l • p (l ^ 3 * t) i) L (fun i => l • b i) := by
  have hpos : ∀ t, 0 < t → 0 < l ^ 3 * t := fun t ht => mul_pos (pow_pos hl 3) ht
  refine ⟨IsEjection.velScale hl h.ejection, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [smul_comm (m _) ((l ^ 2)⁻¹)]
    rw [← Finset.smul_sum, h.centred _ (hpos t ht), smul_zero]
  · have h1 := h.angMom _ (hpos t ht)
    unfold FullImage.angMom at h1 ⊢
    simp only [cross_smul]
    have e : ∑ i, m i * ((l ^ 2)⁻¹ * l * cross (q (l ^ 3 * t) i) (p (l ^ 3 * t) i)) =
        (l ^ 2)⁻¹ * l * ∑ i, m i * cross (q (l ^ 3 * t) i) (p (l ^ 3 * t) i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e, h1, mul_zero]
  · have h1 := h.triangle _ (hpos t ht)
    unfold NonCollinear at h1 ⊢
    beta_reduce
    rw [← smul_sub, ← smul_sub]
    change cross _ _ ≠ 0
    rw [cross_smul]
    have hc : (l ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hl.ne')
    exact mul_ne_zero (mul_ne_zero hc hc) h1

/-- The similarity of `SmallMemberStatement`. -/
theorem IsGoodEjection.similarity {G : ℝ} {m : Fin 3 → ℝ} {q p : ℝ → Fin 3 → Pt}
    {L b : Fin 3 → Pt} {μ : ℝ} (hμ : 0 < μ) (h : IsGoodEjection G m q p L b) :
    IsGoodEjection G m (fun t i => μ ^ 2 • q ((μ⁻¹) ^ 3 * t) i)
      (fun t i => μ⁻¹ • p ((μ⁻¹) ^ 3 * t) i) L (fun i => μ⁻¹ • b i) := by
  have h1 := IsGoodEjection.velScale (inv_pos.2 hμ) h
  have e : ((μ⁻¹) ^ 2)⁻¹ = μ ^ 2 := by rw [inv_pow, inv_inv]
  rw [e] at h1
  exact h1

theorem IsGoodEjection.congr_pos {G : ℝ} {m : Fin 3 → ℝ} {q p q' p' : ℝ → Fin 3 → Pt}
    {L b : Fin 3 → Pt} (h : IsGoodEjection G m q p L b) (hqp : ∀ t, 0 < t → q' t = q t ∧ p' t = p t) :
    IsGoodEjection G m q' p' L b := by
  have hq : ∀ t, 0 < t → q' t = q t := fun t ht => (hqp t ht).1
  have hp : ∀ t, 0 < t → p' t = p t := fun t ht => (hqp t ht).2
  have he := h.ejection
  refine ⟨⟨fun t ht => ?_, fun t ht i => ?_, fun t ht i => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_⟩, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hq t ht]
    exact he.collisionFree t ht
  · have hev : (fun s => q' s i) =ᶠ[𝓝 t] fun s => q s i := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [hq s hs]
    rw [hp t ht]
    exact (he.velocity t ht i).congr_of_eventuallyEq hev
  · have hev : (fun s => p' s i) =ᶠ[𝓝 t] fun s => p s i := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [hp s hs]
    rw [hq t ht]
    exact (he.newton t ht i).congr_of_eventuallyEq hev
  · refine (he.collision i).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hq t ht]
  · refine (he.shape i).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hq t ht]
  · refine (he.outgoing i).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [hp t ht]
  · rw [hq t ht]
    exact h.centred t ht
  · rw [hq t ht, hp t ht]
    exact h.angMom t ht
  · rw [hq t ht]
    exact h.triangle t ht

end CollinearScattering.ScatterSymmetry
