/-
The family of scattering solutions over a region of offsets near the base point, and the
expansions of their outcomes with Lipschitz remainders.
-/
import CollinearScattering.ImpulseAndSphere
import CollinearScattering.Existence

open Filter Topology Set

namespace CollinearScattering

/-- A primitive vanishing at minus infinity tends to the total at plus infinity. -/
theorem HasTotal.tendsto_primitive {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f V : ℝ → F} {l : F} (hf : HasTotal f l) (hV : ∀ t, HasDerivAt V (f t) t)
    (h0 : Tendsto V atBot (𝓝 0)) : Tendsto V atTop (𝓝 l) := by
  obtain ⟨W, hW, hW0, hW1⟩ := hf
  have hd : ∀ t, HasDerivAt (fun t => V t - W t) 0 t := fun t => by
    simpa using (hV t).fun_sub (hW t)
  have hconst : ∀ t, V t - W t = V 0 - W 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  have hc : V 0 - W 0 = 0 := by
    have h1 : Tendsto (fun t => V t - W t) atBot (𝓝 0) := by simpa using h0.sub hW0
    have h2 : Tendsto (fun t => V t - W t) atBot (𝓝 (V 0 - W 0)) := by
      simp only [hconst]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h2 h1
  have hVW : V = W := funext fun t => sub_eq_zero.mp ((hconst t).trans hc)
  rw [hVW]; exact hW1

variable {n : ℕ}

theorem norm_conf_sub_le {e : Pt} (he : ‖e‖ = 1) (x y x' y' : Fin n → ℝ) :
    ‖conf e x y - conf e x' y'‖ ≤ ‖x - x'‖ + ‖y - y'‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have e1 : (conf e x y - conf e x' y') i = (x - x') i • e + (y - y') i • perp e := by
    simp only [conf, Pi.sub_apply, sub_smul]; abel
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, he, norm_perp, he, mul_one, mul_one]
  exact add_le_add (norm_le_pi_norm (x - x') i) (norm_le_pi_norm (y - y') i)

/-- Free lines of configurations near the base point are linearly separated. -/
theorem conf_free_sep_region {e : Pt} (he : ‖e‖ = 1) {x y v : Fin n → ℝ} {umin : ℝ}
    (hu : 0 < umin) (hvmin : ∀ i l, l ≠ i → umin ≤ |v l - v i|)
    (hy : ‖y - v‖ ≤ umin / 4) (hx : ‖x‖ ≤ umin / 4) (t : ℝ) (i j : Fin n) (hij : i ≠ j) :
    umin / 8 * (1 + |t|)
      ≤ ‖(conf e x y + t • beam e v) j - (conf e x y + t • beam e v) i‖ := by
  have hji : j ≠ i := Ne.symm hij
  have hul := hvmin i j hji
  have hu0 : v j - v i ≠ 0 := abs_pos.mp (lt_of_lt_of_le hu hul)
  rw [conf_pair_line e x y v t hu0]
  have hY : 2 * (umin / 4) ≤ |y j - y i| := by
    have a := norm_le_pi_norm (y - v) j
    have b := norm_le_pi_norm (y - v) i
    rw [Real.norm_eq_abs] at a b
    have e1 : (y j - y i) - (v j - v i) = (y - v) j - (y - v) i := by
      simp only [Pi.sub_apply]; ring
    have h1 : |(y j - y i) - (v j - v i)| ≤ umin / 2 := by
      rw [e1]; exact (abs_sub _ _).trans (by linarith)
    have h3 : |v j - v i| - |y j - y i| ≤ |(y j - y i) - (v j - v i)| := by
      rw [abs_sub_comm (y j - y i)]; exact abs_sub_abs_le_abs_sub _ _
    linarith
  have hσ : |sig x v i j| ≤ 1 / 2 := by
    refine (abs_sig_le hu hul).trans ?_
    rw [div_le_iff₀ hu]; linarith
  have hU : 2 * (umin / 4) ≤ |v j - v i| := by linarith
  have h := line0_sep he (by positivity : 0 < umin / 4) hY hU (t + sig x v i j)
  have h3 : |t| - |sig x v i j| ≤ |t + sig x v i j| := by
    have := abs_sub_abs_le_abs_sub t (-sig x v i j)
    simpa [abs_neg] using this
  have ht : 0 ≤ |t| := abs_nonneg t
  nlinarith

/-- `c` is the outcome of a scattering solution with offsets `(x, y)`, incoming beam
`beam e v`, coupling `g`, and pair separations at least `umin / 16 * (1 + |t|)`. -/
def Sol (g : ℝ) (m : Fin n → ℝ) (e : Pt) (v : Fin n → ℝ) (umin : ℝ) (x y : Fin n → ℝ)
    (c : Fin n → Pt) : Prop :=
  ∃ q p : ℝ → Fin n → Pt, IsSolution g m q p ∧ q 0 = conf e x y ∧
    (∀ i, Tendsto (fun t => p t i) atBot (𝓝 (beam e v i))) ∧
    (∀ i, Tendsto (fun t => p t i) atTop (𝓝 (c i))) ∧
    ∀ t i j, i ≠ j → umin / 16 * (1 + |t|) ≤ ‖q t j - q t i‖

variable {g umin : ℝ} {m v x y x' y' : Fin n → ℝ} {e : Pt} {c c' : Fin n → Pt}

theorem Sol.scatters (h : Sol g m e v umin x y c) : Scatters g m (beam e v) c := by
  obtain ⟨q, p, hsol, -, hpast, hfut, -⟩ := h
  exact ⟨q, p, hsol, hpast, hfut⟩

theorem Sol.momentum (h : Sol g m e v umin x y c) : ∑ i, m i • c i = ∑ i, m i • beam e v i := by
  obtain ⟨q, p, hsol, -, hpast, hfut, -⟩ := h
  exact momentum_conserved hsol hpast hfut

theorem Sol.energy (hu : 0 < umin) (h : Sol g m e v umin x y c) :
    ∑ i, m i * ‖c i‖ ^ 2 = ∑ i, m i * ‖beam e v i‖ ^ 2 := by
  obtain ⟨q, p, hsol, -, hpast, hfut, hsep⟩ := h
  exact energy_conserved hsol (by positivity : 0 < umin / 16) one_pos hsep hpast hfut

theorem Sol.near (hg : 0 ≤ g) (hm : ∀ j, 0 ≤ m j) (hu : 0 < umin) (h : Sol g m e v umin x y c) :
    ‖c - beam e v‖ ≤ 2 * forceConst g (umin / 16) m := by
  obtain ⟨q, p, hsol, -, hpast, hfut, hsep⟩ := h
  have hlim : Tendsto (fun t => ‖p t - beam e v‖) atTop (𝓝 ‖c - beam e v‖) :=
    ((tendsto_pi_nhds.2 hfut).sub_const _).norm
  refine le_of_tendsto hlim (Eventually.of_forall fun t => ?_)
  have := norm_p_sub_le hsol hg hm (by positivity : 0 < umin / 16) one_pos hsep hpast t
  simpa using this

/-- Existence of the solution for every offset in the region, for small coupling. -/
theorem exists_Sol (he : ‖e‖ = 1) (hg : 0 ≤ g) (hm : ∀ j, 0 ≤ m j) (hu : 0 < umin)
    (hvmin : ∀ i l, l ≠ i → umin ≤ |v l - v i|)
    (hy : ‖y - v‖ ≤ umin / 4) (hx : ‖x‖ ≤ umin / 4)
    (h1 : 8 * forceConst g (umin / 16) m ≤ umin / 8) (h2 : 4 * lipConst g (umin / 8) m ≤ 1) :
    ∃ c, Sol g m e v umin x y c := by
  have S : Setup g (umin / 8) 1 m (conf e x y) (beam e v) := by
    refine ⟨hg, hm, by positivity, le_rfl, fun t i j hij => ?_, ?_, h2⟩
    · have := conf_free_sep_region he hu hvmin hy hx t i j hij
      have e1 : (conf e x y + t • beam e v) j - (conf e x y + t • beam e v) i
          = (conf e x y j - conf e x y i) + t • (beam e v j - beam e v i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_sub]; abel
      rwa [e1] at this
    · have e1 : umin / 8 / 2 = umin / 16 := by ring
      rw [e1]; linarith
  obtain ⟨q, p, c, hsol, hq0, hpast, hfut, hsep⟩ := exists_scattering_solution S
  refine ⟨c, q, p, hsol, hq0, hpast, hfut, fun t i j hij => ?_⟩
  have := hsep t i j hij
  have e1 : umin / 8 / 2 = umin / 16 := by ring
  rwa [e1] at this

/-- Transverse remainder: outcome minus beam minus the free-line impulse. -/
noncomputable def rT (g : ℝ) (m : Fin n → ℝ) (e : Pt) (v y : Fin n → ℝ) (c : Fin n → Pt) :
    Fin n → Pt :=
  c - beam e v - fun k => (g * Bimp m v y k) • perp e

/-- Longitudinal remainder: longitudinal velocity change minus the second-order model. -/
noncomputable def rL (g : ℝ) (m : Fin n → ℝ) (e : Pt) (v x y : Fin n → ℝ) (c : Fin n → Pt)
    (k : Fin n) : ℝ :=
  (inner ℝ e (c k - beam e v k) : ℝ) - LamK g m e x y v k

theorem remainders_diff (he : ‖e‖ = 1) (hg : 0 ≤ g) (hm : ∀ j, 0 ≤ m j) (hu : 0 < umin)
    (hvmin : ∀ i l, l ≠ i → umin ≤ |v l - v i|)
    (hy : ‖y - v‖ ≤ umin / 4) (hx : ‖x‖ ≤ umin / 4)
    (hy' : ‖y' - v‖ ≤ umin / 4) (hx' : ‖x'‖ ≤ umin / 4)
    (hL : 4 * lipK g (umin / 16) m ≤ 1) (hC16 : 16 * forceConst g (umin / 16) m ≤ umin / 16)
    (hβ : ‖conf e x y - conf e x' y'‖ ≤ umin / 16 / 8)
    (h : Sol g m e v umin x y c) (h' : Sol g m e v umin x' y' c') :
    ‖rT g m e v y c - rT g m e v y' c'‖
        ≤ remConst g (umin / 16) 1 m * ‖conf e x y - conf e x' y'‖ ∧
    ∀ k, |rL g m e v x y c k - rL g m e v x' y' c' k|
        ≤ 2 * (cH g (umin / 16) m v k * ‖conf e x y - conf e x' y'‖) := by
  obtain ⟨q, p, hsol, hq0, hpast, hfut, hsep⟩ := h
  obtain ⟨q', p', hsol', hq0', hpast', hfut', hsep'⟩ := h'
  have hκ : 0 < umin / 16 := by positivity
  have hyne : ∀ {y : Fin n → ℝ}, ‖y - v‖ ≤ umin / 4 → ∀ i l, l ≠ i → y l - y i ≠ 0 := by
    intro y hy i l hli h0
    have a := norm_le_pi_norm (y - v) l
    have b := norm_le_pi_norm (y - v) i
    rw [Real.norm_eq_abs] at a b
    have e1 : v l - v i = -((y - v) l - (y - v) i) := by
      simp only [Pi.sub_apply]; linarith
    have h1 : |v l - v i| ≤ umin / 2 := by
      rw [e1, abs_neg]; exact (abs_sub _ _).trans (by linarith)
    have := hvmin i l hli
    linarith
  have hvne : ∀ i l, l ≠ i → v l - v i ≠ 0 := fun i l hli =>
    abs_pos.mp (lt_of_lt_of_le hu (hvmin i l hli))
  have hfree : ∀ t i j, i ≠ j → umin / 16 * (1 + |t|)
      ≤ ‖(q 0 + t • beam e v) j - (q 0 + t • beam e v) i‖ := by
    intro t i j hij
    rw [hq0]
    have := conf_free_sep_region he hu hvmin hy hx t i j hij
    have ht : 0 ≤ |t| := abs_nonneg t
    nlinarith
  have hfree' : ∀ t i j, i ≠ j → umin / 16 * (1 + |t|)
      ≤ ‖(q' 0 + t • beam e v) j - (q' 0 + t • beam e v) i‖ := by
    intro t i j hij
    rw [hq0']
    have := conf_free_sep_region he hu hvmin hy' hx' t i j hij
    have ht : 0 ≤ |t| := abs_nonneg t
    nlinarith
  have hV : ∀ t, HasDerivAt (V0c g m e x y v) (accel g m (q 0 + t • beam e v)) t := fun t => by
    rw [hq0]; exact hasDerivAt_V0c he (hyne hy) hvne t
  have hV' : ∀ t, HasDerivAt (V0c g m e x' y' v) (accel g m (q' 0 + t • beam e v)) t :=
    fun t => by rw [hq0']; exact hasDerivAt_V0c he (hyne hy') hvne t
  have hV0 : Tendsto (V0c g m e x y v) atBot (𝓝 0) := tendsto_V0c_atBot he hvne
  have hV0' : Tendsto (V0c g m e x' y' v) atBot (𝓝 0) := tendsto_V0c_atBot he hvne
  have hβq : ‖q 0 - q' 0‖ = ‖conf e x y - conf e x' y'‖ := by rw [hq0, hq0']
  constructor
  · -- transverse
    have hC16' : 16 * forceConst g (umin / 16) m ≤ umin / 16 * 1 := by linarith
    have hβ' : ‖q 0 - q' 0‖ ≤ umin / 16 * 1 / 8 := by rw [hβq]; linarith
    have key := first_order_remainder hsol hsol' hg hm hκ le_rfl hsep hsep' hfree' hpast hpast'
      hL hC16' hβ' hV hV' hV0 hV0'
    have hT : Tendsto (V0c g m e x y v) atTop (𝓝 fun k => (g * Bimp m v y k) • perp e) :=
      (total_accel_free he (x := x) (hyne hy) hvne).tendsto_primitive
        (hasDerivAt_V0c he (hyne hy) hvne) hV0
    have hT' : Tendsto (V0c g m e x' y' v) atTop (𝓝 fun k => (g * Bimp m v y' k) • perp e) :=
      (total_accel_free he (x := x') (hyne hy') hvne).tendsto_primitive
        (hasDerivAt_V0c he (hyne hy') hvne) hV0'
    have hlim : Tendsto (fun t => ‖((p t - beam e v) - V0c g m e x y v t)
        - ((p' t - beam e v) - V0c g m e x' y' v t)‖) atTop
        (𝓝 ‖rT g m e v y c - rT g m e v y' c'‖) :=
      ((((tendsto_pi_nhds.2 hfut).sub_const _).sub hT).sub
        (((tendsto_pi_nhds.2 hfut').sub_const _).sub hT')).norm
    refine le_of_tendsto hlim (Eventually.of_forall fun t => ?_)
    have := key t
    rw [hβq, div_one] at this
    exact this
  · intro k
    have hvk : ∀ j, j ≠ k → v j - v k ≠ 0 := fun j hj => hvne k j hj
    have hl := (total_Xil_solution (k := k) hsol hκ one_pos hsep hvk hpast hfut).sub
      (total_model (G := g) (m := m) (x := x) he (hyne hy) hvne k)
    have hl' := (total_Xil_solution (k := k) hsol' hκ one_pos hsep' hvk hpast' hfut').sub
      (total_model (G := g) (m := m) (x := x') he (hyne hy') hvne k)
    rw [← hq0] at hl
    rw [← hq0'] at hl'
    have key := longitudinal_remainder (k := k) hsol hsol' hg hm hκ hsep hsep' hfree hfree'
      hpast hpast' hL hC16 (by rw [hβq]; exact hβ) hV hV' hV0 hV0' hl hl'
    rw [hβq] at key
    exact key

end CollinearScattering
