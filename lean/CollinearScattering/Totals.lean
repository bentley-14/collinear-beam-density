/-
`HasTotal f l`: the function `f` has a primitive that tends to `0` at minus infinity and to `l`
at plus infinity. This is "the integral of `f` over the line is `l`" without measure theory;
all estimates are done by comparing derivatives.
-/
import CollinearScattering.Primitives

open Filter Topology Set

namespace CollinearScattering

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

def HasTotal (f : ℝ → F) (l : F) : Prop :=
  ∃ W : ℝ → F, (∀ t, HasDerivAt W (f t) t) ∧ Tendsto W atBot (𝓝 0) ∧ Tendsto W atTop (𝓝 l)

theorem HasTotal.of_primitive {f W : ℝ → F} {l : F} (hW : ∀ t, HasDerivAt W (f t) t)
    (h0 : Tendsto W atBot (𝓝 0)) (h1 : Tendsto W atTop (𝓝 l)) : HasTotal f l :=
  ⟨W, hW, h0, h1⟩

/-- A primitive with limits `l₀` and `l₁` gives total `l₁ - l₀`. -/
theorem HasTotal.of_primitive' {f W : ℝ → F} {l₀ l₁ : F} (hW : ∀ t, HasDerivAt W (f t) t)
    (h0 : Tendsto W atBot (𝓝 l₀)) (h1 : Tendsto W atTop (𝓝 l₁)) : HasTotal f (l₁ - l₀) :=
  ⟨fun t => W t - l₀, fun t => (hW t).sub_const l₀, by simpa using h0.sub_const l₀,
    h1.sub_const l₀⟩

theorem HasTotal.add {f g : ℝ → F} {l l' : F} (hf : HasTotal f l) (hg : HasTotal g l') :
    HasTotal (fun t => f t + g t) (l + l') := by
  obtain ⟨W, hW, h0, h1⟩ := hf
  obtain ⟨W', hW', h0', h1'⟩ := hg
  exact ⟨fun t => W t + W' t, fun t => (hW t).add (hW' t), by simpa using h0.add h0',
    h1.add h1'⟩

theorem HasTotal.sub {f g : ℝ → F} {l l' : F} (hf : HasTotal f l) (hg : HasTotal g l') :
    HasTotal (fun t => f t - g t) (l - l') := by
  obtain ⟨W, hW, h0, h1⟩ := hf
  obtain ⟨W', hW', h0', h1'⟩ := hg
  exact ⟨fun t => W t - W' t, fun t => (hW t).sub (hW' t), by simpa using h0.sub h0',
    h1.sub h1'⟩

theorem HasTotal.const_smul {f : ℝ → F} {l : F} (hf : HasTotal f l) (c : ℝ) :
    HasTotal (fun t => c • f t) (c • l) := by
  obtain ⟨W, hW, h0, h1⟩ := hf
  exact ⟨fun t => c • W t, fun t => (hW t).const_smul c, by simpa using h0.const_smul c,
    h1.const_smul c⟩

theorem HasTotal.const_mul {f : ℝ → ℝ} {l : ℝ} (hf : HasTotal f l) (c : ℝ) :
    HasTotal (fun t => c * f t) (c * l) := hf.const_smul c

theorem HasTotal.neg {f : ℝ → F} {l : F} (hf : HasTotal f l) : HasTotal (fun t => -f t) (-l) := by
  simpa using hf.const_smul (-1)

theorem hasTotal_zero : HasTotal (fun _ : ℝ => (0 : F)) 0 :=
  ⟨fun _ => 0, fun t => hasDerivAt_const t 0, tendsto_const_nhds, tendsto_const_nhds⟩

theorem HasTotal.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → F} {l : ι → F}
    (h : ∀ i ∈ s, HasTotal (f i) (l i)) : HasTotal (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasTotal_zero (F := F))
  | insert a s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun i his => h i (Finset.mem_insert_of_mem his))

theorem HasTotal.clm {f : ℝ → F} {l : F} (hf : HasTotal f l) (L : F →L[ℝ] F') :
    HasTotal (fun t => L (f t)) (L l) := by
  obtain ⟨W, hW, h0, h1⟩ := hf
  refine ⟨fun t => L (W t), fun t => L.hasFDerivAt.comp_hasDerivAt t (hW t), ?_, ?_⟩
  · simpa [Function.comp_def] using (L.continuous.tendsto 0).comp h0
  · exact (L.continuous.tendsto l).comp h1

theorem HasTotal.shift {f : ℝ → F} {l : F} (hf : HasTotal f l) (τ : ℝ) :
    HasTotal (fun t => f (t + τ)) l := by
  obtain ⟨W, hW, h0, h1⟩ := hf
  refine ⟨fun t => W (t + τ), fun t => ?_, h0.comp (tendsto_atBot_add_const_right _ τ tendsto_id),
    h1.comp (tendsto_atTop_add_const_right _ τ tendsto_id)⟩
  have := HasDerivAt.scomp t (hW (t + τ)) ((hasDerivAt_id t).add_const τ)
  simpa [Function.comp_def] using this

theorem HasTotal.congr {f g : ℝ → F} {l : F} (hf : HasTotal f l) (h : ∀ t, f t = g t) :
    HasTotal g l := by
  have : f = g := funext h
  rwa [← this]

/-- The total is unique. -/
theorem HasTotal.unique {f : ℝ → F} {l l' : F} (hf : HasTotal f l) (hg : HasTotal f l') :
    l = l' := by
  obtain ⟨W, hW, h0, h1⟩ := hf
  obtain ⟨W', hW', h0', h1'⟩ := hg
  have hd : ∀ t, HasDerivAt (fun t => W t - W' t) 0 t := fun t => by
    simpa using (hW t).fun_sub (hW' t)
  have hconst : ∀ t, W t - W' t = W 0 - W' 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  have hlim0 : Tendsto (fun t => W t - W' t) atBot (𝓝 0) := by simpa using h0.sub h0'
  have hc : W 0 - W' 0 = 0 := by
    have : Tendsto (fun t => W t - W' t) atBot (𝓝 (W 0 - W' 0)) := by
      simp only [hconst]; exact tendsto_const_nhds
    exact tendsto_nhds_unique this hlim0
  have hlim1 : Tendsto (fun t => W t - W' t) atTop (𝓝 (l - l')) := h1.sub h1'
  have : Tendsto (fun t => W t - W' t) atTop (𝓝 0) := by
    simp only [hconst, hc]; exact tendsto_const_nhds
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim1 this)

/-- Bound for a total from a decay bound on the integrand. -/
theorem HasTotal.norm_le {f : ℝ → F} {l : F} {c R : ℝ} (hf : HasTotal f l) (hc : 0 ≤ c)
    (hR : 0 < R) (hb : ∀ t, ‖f t‖ ≤ c * ((R + |t|) ^ 2)⁻¹) : ‖l‖ ≤ 2 * c / R := by
  obtain ⟨W, hW, h0, h1⟩ := hf
  exact le_of_tendsto h1.norm (Eventually.of_forall fun t =>
    norm_le_of_deriv_decay hc hR hW hb h0 t)

/-- Existence of the total for a continuous integrand with quadratic decay. -/
theorem exists_hasTotal [CompleteSpace F] {f : ℝ → F} {c R : ℝ} (hf : Continuous f)
    (hR : 1 ≤ R) (hb : ∀ u, ‖f u‖ ≤ c * ((R + |u|) ^ 2)⁻¹) : ∃ l, HasTotal f l := by
  obtain ⟨V, -, hV, -, -, hbot, l, htop⟩ := exists_primitives hf hR hb
  exact ⟨l, V, hV, hbot, htop⟩

end CollinearScattering
