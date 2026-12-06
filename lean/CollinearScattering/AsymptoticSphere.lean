import CollinearScattering.Symmetry
import CollinearScattering.Conservation

/-!
# The outcome of a solution with distinct velocity limits at both ends

For a collision-free solution whose velocities have pairwise distinct limits in the past and in
the future, the mutual distances tend to infinity at both ends, so the kinetic energies of the
two limits agree. With zero momentum at time `0` the past limit, reversed, lies on the energy
sphere of the reversed future limit.
-/

open Filter Topology

namespace CollinearScattering.AsymptoticSphere

open CollinearScattering

/-- A curve whose velocity tends to a nonzero limit leaves every bounded set. -/
theorem tendsto_norm_atTop {f g : ℝ → Pt} {c : Pt} (hd : ∀ t, HasDerivAt f (g t) t)
    (hg : Tendsto g atTop (𝓝 c)) (hc : c ≠ 0) : Tendsto (fun t => ‖f t‖) atTop atTop := by
  have hk : 0 < ‖c‖ ^ 2 := by positivity
  set k : ℝ := ‖c‖ ^ 2 / 2 with hkdef
  have hφ : ∀ t, HasDerivAt (fun s => (inner ℝ c (f s) : ℝ) - k * s)
      ((inner ℝ c (g t) : ℝ) - k) t := fun t => by
    have h1 := (hasDerivAt_const t c).inner ℝ (hd t)
    simp only [inner_zero_left, add_zero] at h1
    have h2 : HasDerivAt (fun s : ℝ => k * s) k t := by
      simpa using (hasDerivAt_id t).const_mul k
    exact h1.fun_sub h2
  have hlim : Tendsto (fun t => (inner ℝ c (g t) : ℝ)) atTop (𝓝 (inner ℝ c c)) :=
    tendsto_const_nhds.inner hg
  have hev : ∀ᶠ t in atTop, k < (inner ℝ c (g t) : ℝ) := by
    refine hlim.eventually (lt_mem_nhds ?_)
    rw [real_inner_self_eq_norm_sq]; rw [hkdef]; linarith
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  have hmono : MonotoneOn (fun s => (inner ℝ c (f s) : ℝ) - k * s) (Set.Ici T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T)
      (fun t _ => (hφ t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
    rw [interior_Ici] at ht
    rw [(hφ t).deriv]
    linarith [hT t ht.le]
  have hlin : Tendsto (fun t : ℝ => ((inner ℝ c (f T) : ℝ) - k * T + k * t) / ‖c‖) atTop atTop :=
    (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by positivity))).atTop_div_const
      (norm_pos_iff.2 hc)
  refine tendsto_atTop_mono' _ ?_ hlin
  filter_upwards [eventually_ge_atTop T] with t ht
  have h1 := hmono (Set.self_mem_Ici) (Set.mem_Ici.2 ht) ht
  simp only at h1
  have h2 : (inner ℝ c (f t) : ℝ) ≤ ‖c‖ * ‖f t‖ := real_inner_le_norm c (f t)
  rw [div_le_iff₀ (norm_pos_iff.2 hc)]
  linarith [mul_comm ‖c‖ ‖f t‖]

/-- The same in the past. -/
theorem tendsto_norm_atBot {f g : ℝ → Pt} {c : Pt} (hd : ∀ t, HasDerivAt f (g t) t)
    (hg : Tendsto g atBot (𝓝 c)) (hc : c ≠ 0) : Tendsto (fun t => ‖f t‖) atBot atTop := by
  have hd' : ∀ t, HasDerivAt (fun s => f (-s)) (-g (-t)) t := fun t => by
    have := (hd (-t)).scomp t (hasDerivAt_neg t)
    simp only [neg_smul, one_smul] at this
    exact this
  have hg' : Tendsto (fun t => -g (-t)) atTop (𝓝 (-c)) := (hg.comp tendsto_neg_atTop_atBot).neg
  have h := tendsto_norm_atTop hd' hg' (neg_ne_zero.2 hc)
  have h2 := h.comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def] using h2

variable {G : ℝ} {m : Fin 3 → ℝ} {q p : ℝ → Fin 3 → Pt}

/-- The potential tends to zero along a filter on which the velocities have pairwise distinct
limits and all mutual distances tend to infinity. -/
theorem tendsto_pot2_zero_of_dist {l : Filter ℝ}
    (h : ∀ i j, i ≠ j → Tendsto (fun t => ‖q t j - q t i‖) l atTop) :
    Tendsto (fun t => pot2 m (q t)) l (𝓝 0) := by
  unfold pot2
  suffices key : Tendsto (fun t => ∑ i, ∑ j, (if j = i then 0 else m i * m j * ‖q t j - q t i‖⁻¹))
      l (𝓝 (∑ _i : Fin 3, ∑ _j : Fin 3, (0 : ℝ))) by simpa using key
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  by_cases hji : j = i
  · simp only [if_pos hji]; exact tendsto_const_nhds
  · simp only [if_neg hji]
    have hz : Tendsto (fun t => ‖q t j - q t i‖⁻¹) l (𝓝 0) :=
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (h i j (Ne.symm hji))
    simpa using hz.const_mul (m i * m j)

/-- Energy: distinct limits at both ends have the same kinetic energy. -/
theorem energy_of_distinct (hsol : IsSolution G m q p) {a b : Fin 3 → Pt}
    (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (hfut : ∀ i, Tendsto (fun t => p t i) atTop (𝓝 (b i)))
    (ha : ∀ i j, i ≠ j → a i ≠ a j) (hb : ∀ i j, i ≠ j → b i ≠ b j) :
    ∑ i, m i * ‖b i‖ ^ 2 = ∑ i, m i * ‖a i‖ ^ 2 := by
  set f : ℝ → ℝ := fun s => energy2 G m (q s) (p s) with hf
  have hd := hasDerivAt_energy2 hsol
  have hconst : ∀ t, f t = f 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  have hfc : f = fun _ => f 0 := funext hconst
  have hdiff : ∀ i j t, HasDerivAt (fun s => q s j - q s i) (p t j - p t i) t := fun i j t =>
    (hsol.velocity t j).sub (hsol.velocity t i)
  have hT : ∀ i j, i ≠ j → Tendsto (fun t => ‖q t j - q t i‖) atTop atTop := fun i j hij =>
    tendsto_norm_atTop (hdiff i j) ((hfut j).sub (hfut i)) (sub_ne_zero.2 (hb j i (Ne.symm hij)))
  have hB : ∀ i j, i ≠ j → Tendsto (fun t => ‖q t j - q t i‖) atBot atTop := fun i j hij =>
    tendsto_norm_atBot (hdiff i j) ((hpast j).sub (hpast i)) (sub_ne_zero.2 (ha j i (Ne.symm hij)))
  have h1 : Tendsto f atTop (𝓝 (∑ i, m i * ‖b i‖ ^ 2 - G * 0)) :=
    (tendsto_finsetSum _ fun i _ => (((hfut i).norm).pow 2).const_mul (m i)).sub
      ((tendsto_pot2_zero_of_dist hT).const_mul G)
  have h2 : Tendsto f atBot (𝓝 (∑ i, m i * ‖a i‖ ^ 2 - G * 0)) :=
    (tendsto_finsetSum _ fun i _ => (((hpast i).norm).pow 2).const_mul (m i)).sub
      ((tendsto_pot2_zero_of_dist hB).const_mul G)
  rw [hfc] at h1 h2
  have e1 := tendsto_nhds_unique h1 tendsto_const_nhds
  have e2 := tendsto_nhds_unique h2 tendsto_const_nhds
  linarith

/-- The total momentum of unit masses is constant in time. -/
theorem momentum_const (hsol : IsSolution G (fun _ => 1) q p) (t : ℝ) :
    ∑ i, p t i = ∑ i, p 0 i := by
  refine ext_inner_left ℝ fun c => ?_
  set f : ℝ → ℝ := fun t => ∑ i, (inner ℝ c (p t i) : ℝ) with hf
  have hd : ∀ t, HasDerivAt f 0 t := by
    intro t
    have h := HasDerivAt.fun_sum (u := Finset.univ) (A := fun i s => (inner ℝ c (p s i) : ℝ))
      (A' := fun i => (inner ℝ c (accel G (fun _ => 1) (q t) i) : ℝ))
      (fun i _ => by
        have h1 := (hasDerivAt_const t c).inner ℝ (hsol.newton t i)
        simpa using h1)
    have hz := sum_inner_accel_eq_zero (G := G) (m := fun _ : Fin 3 => (1 : ℝ)) c (q t)
    simp only [one_mul] at hz
    rw [hz] at h
    exact h
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  simpa [hf, inner_sum] using this

/-- **The reversed past limit lies on the energy sphere of the reversed future limit.** -/
theorem neg_past_mem_energySphere {Q P : ℝ → Fin 3 → Pt} (hsol : IsSolution 1 (fun _ => 1) Q P)
    {a b : Fin 3 → Pt} (hfut : ∀ i, Tendsto (fun t => P t i) atTop (𝓝 (-a i)))
    (hpast : ∀ i, Tendsto (fun t => P t i) atBot (𝓝 (b i)))
    (ha : ∀ i j, i ≠ j → a i ≠ a j) (hb : ∀ i j, i ≠ j → b i ≠ b j)
    (h0 : P 0 0 + P 0 1 + P 0 2 = 0) : -b ∈ EnergySphere (fun _ => 1) a := by
  refine ⟨?_, ?_, fun i j hij h => hb i j hij (neg_injective h)⟩
  · have hlim : Tendsto (fun t => ∑ i, P t i) atBot (𝓝 (∑ i, b i)) :=
      tendsto_finsetSum _ fun i _ => hpast i
    have hc : (fun t => ∑ i, P t i) = fun _ => (0 : Pt) := funext fun t => by
      rw [momentum_const hsol t, Fin.sum_univ_three, h0]
    rw [hc] at hlim
    have := tendsto_nhds_unique hlim tendsto_const_nhds
    simp only [Pi.neg_apply, one_smul, Finset.sum_neg_distrib, this, neg_zero]
  · have h := energy_of_distinct hsol hpast hfut hb
      (fun i j hij h => ha i j hij (neg_injective h))
    simpa using h.symm

/-- The past limit is determined by the state at time `0`. -/
theorem past_limit_unique {Q P Q' P' : ℝ → Fin 3 → Pt} (h : IsSolution 1 (fun _ => 1) Q P)
    (h' : IsSolution 1 (fun _ => 1) Q' P') (hq : Q 0 = Q' 0) (hp : P 0 = P' 0)
    {b b' : Fin 3 → Pt} (hb : ∀ i, Tendsto (fun t => P t i) atBot (𝓝 (b i)))
    (hb' : ∀ i, Tendsto (fun t => P' t i) atBot (𝓝 (b' i))) : b = b' := by
  funext i
  have hPP : (fun t => P t i) = fun t => P' t i := funext fun t => by
    rw [(IsSolution.unique zero_le_one (fun _ => zero_le_one) h h' hq hp t).2]
  have hbi := hb i
  rw [hPP] at hbi
  exact tendsto_nhds_unique hbi (hb' i)

end CollinearScattering.AsymptoticSphere
