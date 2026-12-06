import CollinearScattering.CollisionAsymptotics

/-!
# Order-preserving comparison of two gap solutions with the same velocities at infinity

Three bodies on a line have two gaps `g₀, g₁ > 0` with
`g₀'' = gapForce p₀ q₀ g₀ g₁` and `g₁'' = gapForce p₁ q₁ g₁ g₀`, where `p, q ≥ 0`.
The force on a gap increases with the gap itself (`gapForce_mono_self`) and decreases with the
other gap (`CollisionAsymptotics.gapForce_antitone`), so the system is cooperative in the
variables `(g₀, -g₁)`.

Main results (time is `s > S`, the far field is `s → +∞`):

* `gapForce_mono_self`: the force on a gap is nondecreasing in that gap.
* `tail_bound`: a function with nondecreasing derivative on `[a, ∞)`, whose derivative tends to
  `0` and which itself tends to `c` at `+∞`, is at least `c` and has nonpositive derivative on
  `[a, ∞)`.
* `forall_gt_of_downward`: continuity induction downwards on an open half-line `(S, ∞)`.
* `gap_comparison`: let `(g, v)` and `(k, w)` be two solutions on `(S, ∞)` whose velocity
  differences tend to `0` at `+∞`, and whose gap differences `k₀ - g₀` and `g₁ - k₁` tend to
  positive limits `c₀`, `c₁`. Then `k₀ - g₀ ≥ c₀` and `g₁ - k₁ ≥ c₁` on all of `(S, ∞)`, and the
  velocity differences `w₀ - v₀`, `v₁ - w₁` are nonpositive there.
* `no_common_collision`: under these hypotheses with `S = 0`, the second gap `g₁` of the first
  solution cannot close at time `0`.
* `gap_comparison'`, `no_common_collision'`: the same statements with the two solutions (or,
  what is the same, the two gaps) exchanged; there the first gap `g₀` cannot close at time `0`.
-/

open Set Filter Topology

namespace CollinearScattering.GapComparison

open CollisionAsymptotics

/-! ## Monotonicity of the force in its own gap -/

/-- The force on a gap is nondecreasing in that gap: both `-p / s²` and `-q / (s + y)²` increase
with `s`. -/
lemma gapForce_mono_self {p q s s' y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < s) (hss : s ≤ s')
    (hy : 0 < y) : gapForce p q s y ≤ gapForce p q s' y := by
  have hs' : 0 < s' := hs.trans_le hss
  have h1 : 1 / s' ^ 2 ≤ 1 / s ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hs.le hss 2)
  have h2 : 1 / (s' + y) ^ 2 ≤ 1 / (s + y) ^ 2 :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have h3 := mul_le_mul_of_nonneg_left h1 hp
  have h4 := mul_le_mul_of_nonneg_left h2 hq
  unfold gapForce
  have e1 : -p / s ^ 2 + q * (1 / y ^ 2 - 1 / (s + y) ^ 2)
      = -(p * (1 / s ^ 2)) + q * (1 / y ^ 2) - q * (1 / (s + y) ^ 2) := by ring
  have e2 : -p / s' ^ 2 + q * (1 / y ^ 2 - 1 / (s' + y) ^ 2)
      = -(p * (1 / s' ^ 2)) + q * (1 / y ^ 2) - q * (1 / (s' + y) ^ 2) := by ring
  rw [e1, e2]
  linarith

/-! ## Two general tools -/

/-- A function `η` on `[a, ∞)` whose derivative `ζ` is nondecreasing (its derivative `f` is
nonnegative), with `ζ → 0` and `η → c` at `+∞`, satisfies `c ≤ η` and `ζ ≤ 0` on `[a, ∞)`. -/
lemma tail_bound {η ζ f : ℝ → ℝ} {a c : ℝ}
    (hη : ∀ t, a ≤ t → HasDerivAt η (ζ t) t)
    (hζ : ∀ t, a ≤ t → HasDerivAt ζ (f t) t)
    (hf : ∀ t, a ≤ t → 0 ≤ f t)
    (hc : Tendsto η atTop (𝓝 c)) (h0 : Tendsto ζ atTop (𝓝 0)) :
    ∀ t, a ≤ t → c ≤ η t ∧ ζ t ≤ 0 := by
  have hmono : MonotoneOn ζ (Ici a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici a)
    · exact fun t ht => (hζ t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hζ t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hζ t (interior_subset ht)).deriv]
      exact hf t (interior_subset ht)
  have hζle : ∀ t, a ≤ t → ζ t ≤ 0 := by
    intro t ht
    refine ge_of_tendsto h0 ?_
    filter_upwards [eventually_ge_atTop t] with u hu
    exact hmono ht (ht.trans hu) hu
  have hanti : AntitoneOn η (Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a)
    · exact fun t ht => (hη t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hη t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hη t (interior_subset ht)).deriv]
      exact hζle t (interior_subset ht)
  intro t ht
  refine ⟨?_, hζle t ht⟩
  refine le_of_tendsto hc ?_
  filter_upwards [eventually_ge_atTop t] with u hu
  exact hanti ht (ht.trans hu) hu

/-- Continuity induction downwards on `(S, ∞)`: if `P` holds on some half-line `[a, ∞)` with
`a > S`, and whenever `P` holds on `(a, ∞)` with `a > S` it holds on `[b, ∞)` for some
`S < b < a`, then `P` holds on all of `(S, ∞)`. -/
lemma forall_gt_of_downward {S : ℝ} {P : ℝ → Prop}
    (hne : ∃ a, S < a ∧ ∀ t, a ≤ t → P t)
    (hstep : ∀ a, S < a → (∀ t, a < t → P t) → ∃ b, S < b ∧ b < a ∧ ∀ t, b ≤ t → P t) :
    ∀ s, S < s → P s := by
  obtain ⟨A, hA⟩ : ∃ A : Set ℝ, A = {a : ℝ | S < a ∧ ∀ t, a ≤ t → P t} := ⟨_, rfl⟩
  have hmem : ∀ a, a ∈ A ↔ (S < a ∧ ∀ t, a ≤ t → P t) := by
    intro a
    rw [hA]
    exact Iff.rfl
  have hAne : A.Nonempty := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, (hmem a).mpr ha⟩
  have hbdd : BddBelow A := ⟨S, fun a ha => ((hmem a).mp ha).1.le⟩
  have htail : ∀ t, sInf A < t → P t := by
    intro t ht
    obtain ⟨a, haA, hat⟩ := exists_lt_of_csInf_lt hAne ht
    exact ((hmem a).mp haA).2 t hat.le
  have hSle : S ≤ sInf A := le_csInf hAne (fun a ha => ((hmem a).mp ha).1.le)
  have heq : sInf A = S := by
    by_contra hne'
    have hlt : S < sInf A := lt_of_le_of_ne hSle (Ne.symm hne')
    obtain ⟨b, hSb, hb, hbP⟩ := hstep (sInf A) hlt htail
    have hbA : b ∈ A := (hmem b).mpr ⟨hSb, hbP⟩
    exact absurd (csInf_le hbdd hbA) (not_le.mpr hb)
  intro s hs
  apply htail
  rw [heq]
  exact hs

/-! ## The comparison theorem -/

/-- On a half-line `[a, ∞)` where the two solutions are ordered (`g₀ ≤ k₀` and `k₁ ≤ g₁`), the
differences are convex, hence bounded below by their limits, and their derivatives are
nonpositive. -/
private lemma tail_core {p₀ q₀ p₁ q₁ : ℝ} (hp₀ : 0 ≤ p₀) (hq₀ : 0 ≤ q₀) (hp₁ : 0 ≤ p₁)
    (hq₁ : 0 ≤ q₁)
    {g₀ g₁ v₀ v₁ k₀ k₁ w₀ w₁ : ℝ → ℝ} {S c₀ c₁ : ℝ}
    (hg : ∀ s, S < s → HasDerivAt g₀ (v₀ s) s ∧ HasDerivAt g₁ (v₁ s) s ∧
      HasDerivAt v₀ (gapForce p₀ q₀ (g₀ s) (g₁ s)) s ∧
      HasDerivAt v₁ (gapForce p₁ q₁ (g₁ s) (g₀ s)) s)
    (hk : ∀ s, S < s → HasDerivAt k₀ (w₀ s) s ∧ HasDerivAt k₁ (w₁ s) s ∧
      HasDerivAt w₀ (gapForce p₀ q₀ (k₀ s) (k₁ s)) s ∧
      HasDerivAt w₁ (gapForce p₁ q₁ (k₁ s) (k₀ s)) s)
    (hpos : ∀ s, S < s → 0 < g₀ s ∧ 0 < g₁ s ∧ 0 < k₀ s ∧ 0 < k₁ s)
    (hl₀ : Tendsto (fun s => k₀ s - g₀ s) atTop (𝓝 c₀))
    (hl₁ : Tendsto (fun s => g₁ s - k₁ s) atTop (𝓝 c₁))
    (hd₀ : Tendsto (fun s => w₀ s - v₀ s) atTop (𝓝 0))
    (hd₁ : Tendsto (fun s => v₁ s - w₁ s) atTop (𝓝 0))
    {a : ℝ} (ha : S < a) (hord : ∀ t, a ≤ t → g₀ t ≤ k₀ t ∧ k₁ t ≤ g₁ t) :
    ∀ t, a ≤ t → c₀ ≤ k₀ t - g₀ t ∧ c₁ ≤ g₁ t - k₁ t ∧ w₀ t - v₀ t ≤ 0 ∧ v₁ t - w₁ t ≤ 0 := by
  have hSt : ∀ t, a ≤ t → S < t := fun t ht => ha.trans_le ht
  have A0 := tail_bound (η := fun s => k₀ s - g₀ s) (ζ := fun s => w₀ s - v₀ s)
    (f := fun s => gapForce p₀ q₀ (k₀ s) (k₁ s) - gapForce p₀ q₀ (g₀ s) (g₁ s))
    (a := a) (c := c₀)
    (fun t ht => (hk t (hSt t ht)).1.sub (hg t (hSt t ht)).1)
    (fun t ht => (hk t (hSt t ht)).2.2.1.sub (hg t (hSt t ht)).2.2.1)
    (fun t ht => by
      obtain ⟨h0, h1⟩ := hord t ht
      obtain ⟨pg₀, _, _, pk₁⟩ := hpos t (hSt t ht)
      exact sub_nonneg.mpr ((gapForce_antitone hq₀ pg₀ pk₁ h1).trans
        (gapForce_mono_self hp₀ hq₀ pg₀ h0 pk₁)))
    hl₀ hd₀
  have A1 := tail_bound (η := fun s => g₁ s - k₁ s) (ζ := fun s => v₁ s - w₁ s)
    (f := fun s => gapForce p₁ q₁ (g₁ s) (g₀ s) - gapForce p₁ q₁ (k₁ s) (k₀ s))
    (a := a) (c := c₁)
    (fun t ht => (hg t (hSt t ht)).2.1.sub (hk t (hSt t ht)).2.1)
    (fun t ht => (hg t (hSt t ht)).2.2.2.sub (hk t (hSt t ht)).2.2.2)
    (fun t ht => by
      obtain ⟨h0, h1⟩ := hord t ht
      obtain ⟨pg₀, _, _, pk₁⟩ := hpos t (hSt t ht)
      exact sub_nonneg.mpr ((gapForce_antitone hq₁ pk₁ pg₀ h0).trans
        (gapForce_mono_self hp₁ hq₁ pk₁ h1 pg₀)))
    hl₁ hd₁
  intro t ht
  exact ⟨(A0 t ht).1, (A1 t ht).1, (A0 t ht).2, (A1 t ht).2⟩

/-- **Comparison of two solutions with the same velocities at infinity.** Let `(g, v)` and
`(k, w)` solve the gap equations on `(S, ∞)` with positive gaps. Suppose the velocity differences
tend to `0` at `+∞` and the gap differences `k₀ - g₀`, `g₁ - k₁` tend to positive limits `c₀`,
`c₁`. Then on all of `(S, ∞)` the differences stay above their limits, and the velocity
differences `w₀ - v₀`, `v₁ - w₁` are nonpositive. -/
theorem gap_comparison {p₀ q₀ p₁ q₁ : ℝ} (hp₀ : 0 ≤ p₀) (hq₀ : 0 ≤ q₀) (hp₁ : 0 ≤ p₁)
    (hq₁ : 0 ≤ q₁)
    {g₀ g₁ v₀ v₁ k₀ k₁ w₀ w₁ : ℝ → ℝ} {S c₀ c₁ : ℝ}
    (hg : ∀ s, S < s → HasDerivAt g₀ (v₀ s) s ∧ HasDerivAt g₁ (v₁ s) s ∧
      HasDerivAt v₀ (gapForce p₀ q₀ (g₀ s) (g₁ s)) s ∧
      HasDerivAt v₁ (gapForce p₁ q₁ (g₁ s) (g₀ s)) s)
    (hk : ∀ s, S < s → HasDerivAt k₀ (w₀ s) s ∧ HasDerivAt k₁ (w₁ s) s ∧
      HasDerivAt w₀ (gapForce p₀ q₀ (k₀ s) (k₁ s)) s ∧
      HasDerivAt w₁ (gapForce p₁ q₁ (k₁ s) (k₀ s)) s)
    (hpos : ∀ s, S < s → 0 < g₀ s ∧ 0 < g₁ s ∧ 0 < k₀ s ∧ 0 < k₁ s)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hl₀ : Tendsto (fun s => k₀ s - g₀ s) atTop (𝓝 c₀))
    (hl₁ : Tendsto (fun s => g₁ s - k₁ s) atTop (𝓝 c₁))
    (hd₀ : Tendsto (fun s => w₀ s - v₀ s) atTop (𝓝 0))
    (hd₁ : Tendsto (fun s => v₁ s - w₁ s) atTop (𝓝 0)) :
    ∀ s, S < s → c₀ ≤ k₀ s - g₀ s ∧ c₁ ≤ g₁ s - k₁ s ∧ w₀ s - v₀ s ≤ 0 ∧ v₁ s - w₁ s ≤ 0 := by
  have core := fun (a : ℝ) (ha : S < a) (hord : ∀ t, a ≤ t → g₀ t ≤ k₀ t ∧ k₁ t ≤ g₁ t) =>
    tail_core hp₀ hq₀ hp₁ hq₁ hg hk hpos hl₀ hl₁ hd₀ hd₁ ha hord
  have hcont₀ : ∀ s, S < s → ContinuousAt (fun s => k₀ s - g₀ s) s :=
    fun s hs => ((hk s hs).1.sub (hg s hs).1).continuousAt
  have hcont₁ : ∀ s, S < s → ContinuousAt (fun s => g₁ s - k₁ s) s :=
    fun s hs => ((hg s hs).2.1.sub (hk s hs).2.1).continuousAt
  -- the ordering holds near `+∞`
  have hne : ∃ a, S < a ∧ ∀ t, a ≤ t → (c₀ ≤ k₀ t - g₀ t ∧ c₁ ≤ g₁ t - k₁ t) := by
    have e₀ : ∀ᶠ s in atTop, 0 < k₀ s - g₀ s := hl₀.eventually (lt_mem_nhds hc₀)
    have e₁ : ∀ᶠ s in atTop, 0 < g₁ s - k₁ s := hl₁.eventually (lt_mem_nhds hc₁)
    obtain ⟨a, ha⟩ := (e₀.and (e₁.and (eventually_gt_atTop S))).exists_forall_of_atTop
    have hSa : S < a := (ha a le_rfl).2.2
    refine ⟨a, hSa, fun t ht => ?_⟩
    have h := core a hSa
      (fun u hu => ⟨by linarith [(ha u hu).1], by linarith [(ha u hu).2.1]⟩) t ht
    exact ⟨h.1, h.2.1⟩
  -- the ordering extends below any half-line on which the lower bounds hold
  have hstep : ∀ a, S < a → (∀ t, a < t → (c₀ ≤ k₀ t - g₀ t ∧ c₁ ≤ g₁ t - k₁ t)) →
      ∃ b, S < b ∧ b < a ∧ ∀ t, b ≤ t → (c₀ ≤ k₀ t - g₀ t ∧ c₁ ≤ g₁ t - k₁ t) := by
    intro a ha htail
    have h0 : c₀ ≤ k₀ a - g₀ a := by
      have hT : Tendsto (fun s => k₀ s - g₀ s) (𝓝[>] a) (𝓝 (k₀ a - g₀ a)) :=
        (hcont₀ a ha).tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hT ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (htail t ht).1
    have h1 : c₁ ≤ g₁ a - k₁ a := by
      have hT : Tendsto (fun s => g₁ s - k₁ s) (𝓝[>] a) (𝓝 (g₁ a - k₁ a)) :=
        (hcont₁ a ha).tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hT ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (htail t ht).2
    have e₀ : ∀ᶠ t in 𝓝 a, 0 < k₀ t - g₀ t :=
      (hcont₀ a ha).tendsto.eventually (lt_mem_nhds (hc₀.trans_le h0))
    have e₁ : ∀ᶠ t in 𝓝 a, 0 < g₁ t - k₁ t :=
      (hcont₁ a ha).tendsto.eventually (lt_mem_nhds (hc₁.trans_le h1))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (e₀.and e₁)
    have hb : S < max (a - δ / 2) ((a + S) / 2) := lt_max_of_lt_right (by linarith)
    refine ⟨max (a - δ / 2) ((a + S) / 2), hb, max_lt (by linarith) (by linarith),
      fun t ht => ?_⟩
    have h := core _ hb (fun u hu => by
      rcases le_or_gt u a with hua | hua
      · have hu1 : a - δ / 2 ≤ u := (le_max_left _ _).trans hu
        have hd : dist u a < δ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith
        have h2 := hball hd
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · have h2 := htail u hua
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩) t ht
    exact ⟨h.1, h.2.1⟩
  have key := forall_gt_of_downward hne hstep
  intro s hs
  refine core s hs (fun u hu => ?_) s le_rfl
  have h2 := key u (hs.trans_le hu)
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-- **No common triple collision.** Under the hypotheses of `gap_comparison` with `S = 0`, the
second gap of the first solution cannot close at time `0`: it stays above `c₁` because
`0 < k₁ s ≤ g₁ s - c₁` for all `s > 0`. -/
theorem no_common_collision {p₀ q₀ p₁ q₁ : ℝ} (hp₀ : 0 ≤ p₀) (hq₀ : 0 ≤ q₀) (hp₁ : 0 ≤ p₁)
    (hq₁ : 0 ≤ q₁)
    {g₀ g₁ v₀ v₁ k₀ k₁ w₀ w₁ : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hg : ∀ s, 0 < s → HasDerivAt g₀ (v₀ s) s ∧ HasDerivAt g₁ (v₁ s) s ∧
      HasDerivAt v₀ (gapForce p₀ q₀ (g₀ s) (g₁ s)) s ∧
      HasDerivAt v₁ (gapForce p₁ q₁ (g₁ s) (g₀ s)) s)
    (hk : ∀ s, 0 < s → HasDerivAt k₀ (w₀ s) s ∧ HasDerivAt k₁ (w₁ s) s ∧
      HasDerivAt w₀ (gapForce p₀ q₀ (k₀ s) (k₁ s)) s ∧
      HasDerivAt w₁ (gapForce p₁ q₁ (k₁ s) (k₀ s)) s)
    (hpos : ∀ s, 0 < s → 0 < g₀ s ∧ 0 < g₁ s ∧ 0 < k₀ s ∧ 0 < k₁ s)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hl₀ : Tendsto (fun s => k₀ s - g₀ s) atTop (𝓝 c₀))
    (hl₁ : Tendsto (fun s => g₁ s - k₁ s) atTop (𝓝 c₁))
    (hd₀ : Tendsto (fun s => w₀ s - v₀ s) atTop (𝓝 0))
    (hd₁ : Tendsto (fun s => v₁ s - w₁ s) atTop (𝓝 0))
    (h0 : Tendsto g₁ (𝓝[>] 0) (𝓝 0)) : False := by
  have h := gap_comparison hp₀ hq₀ hp₁ hq₁ hg hk hpos hc₀ hc₁ hl₀ hl₁ hd₀ hd₁
  have hle : c₁ ≤ 0 := by
    refine ge_of_tendsto h0 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h1 := (h s hs).2.1
    have h2 := (hpos s hs).2.2.2
    linarith
  linarith

/-! ## The symmetric statements -/

/-- `gap_comparison` with the two solutions exchanged (equivalently, with the two gaps
exchanged): here `g₀ - k₀` and `k₁ - g₁` tend to positive limits. -/
theorem gap_comparison' {p₀ q₀ p₁ q₁ : ℝ} (hp₀ : 0 ≤ p₀) (hq₀ : 0 ≤ q₀) (hp₁ : 0 ≤ p₁)
    (hq₁ : 0 ≤ q₁)
    {g₀ g₁ v₀ v₁ k₀ k₁ w₀ w₁ : ℝ → ℝ} {S c₀ c₁ : ℝ}
    (hg : ∀ s, S < s → HasDerivAt g₀ (v₀ s) s ∧ HasDerivAt g₁ (v₁ s) s ∧
      HasDerivAt v₀ (gapForce p₀ q₀ (g₀ s) (g₁ s)) s ∧
      HasDerivAt v₁ (gapForce p₁ q₁ (g₁ s) (g₀ s)) s)
    (hk : ∀ s, S < s → HasDerivAt k₀ (w₀ s) s ∧ HasDerivAt k₁ (w₁ s) s ∧
      HasDerivAt w₀ (gapForce p₀ q₀ (k₀ s) (k₁ s)) s ∧
      HasDerivAt w₁ (gapForce p₁ q₁ (k₁ s) (k₀ s)) s)
    (hpos : ∀ s, S < s → 0 < g₀ s ∧ 0 < g₁ s ∧ 0 < k₀ s ∧ 0 < k₁ s)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hl₀ : Tendsto (fun s => g₀ s - k₀ s) atTop (𝓝 c₀))
    (hl₁ : Tendsto (fun s => k₁ s - g₁ s) atTop (𝓝 c₁))
    (hd₀ : Tendsto (fun s => v₀ s - w₀ s) atTop (𝓝 0))
    (hd₁ : Tendsto (fun s => w₁ s - v₁ s) atTop (𝓝 0)) :
    ∀ s, S < s → c₀ ≤ g₀ s - k₀ s ∧ c₁ ≤ k₁ s - g₁ s ∧ v₀ s - w₀ s ≤ 0 ∧ w₁ s - v₁ s ≤ 0 :=
  gap_comparison hp₀ hq₀ hp₁ hq₁ hk hg
    (fun s hs => ⟨(hpos s hs).2.2.1, (hpos s hs).2.2.2, (hpos s hs).1, (hpos s hs).2.1⟩)
    hc₀ hc₁ hl₀ hl₁ hd₀ hd₁

/-- `no_common_collision` with the two gaps exchanged: under the hypotheses of `gap_comparison'`
with `S = 0`, the first gap of the first solution cannot close at time `0`. -/
theorem no_common_collision' {p₀ q₀ p₁ q₁ : ℝ} (hp₀ : 0 ≤ p₀) (hq₀ : 0 ≤ q₀) (hp₁ : 0 ≤ p₁)
    (hq₁ : 0 ≤ q₁)
    {g₀ g₁ v₀ v₁ k₀ k₁ w₀ w₁ : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hg : ∀ s, 0 < s → HasDerivAt g₀ (v₀ s) s ∧ HasDerivAt g₁ (v₁ s) s ∧
      HasDerivAt v₀ (gapForce p₀ q₀ (g₀ s) (g₁ s)) s ∧
      HasDerivAt v₁ (gapForce p₁ q₁ (g₁ s) (g₀ s)) s)
    (hk : ∀ s, 0 < s → HasDerivAt k₀ (w₀ s) s ∧ HasDerivAt k₁ (w₁ s) s ∧
      HasDerivAt w₀ (gapForce p₀ q₀ (k₀ s) (k₁ s)) s ∧
      HasDerivAt w₁ (gapForce p₁ q₁ (k₁ s) (k₀ s)) s)
    (hpos : ∀ s, 0 < s → 0 < g₀ s ∧ 0 < g₁ s ∧ 0 < k₀ s ∧ 0 < k₁ s)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hl₀ : Tendsto (fun s => g₀ s - k₀ s) atTop (𝓝 c₀))
    (hl₁ : Tendsto (fun s => k₁ s - g₁ s) atTop (𝓝 c₁))
    (hd₀ : Tendsto (fun s => v₀ s - w₀ s) atTop (𝓝 0))
    (hd₁ : Tendsto (fun s => w₁ s - v₁ s) atTop (𝓝 0))
    (h0 : Tendsto g₀ (𝓝[>] 0) (𝓝 0)) : False := by
  have h := gap_comparison' hp₀ hq₀ hp₁ hq₁ hg hk hpos hc₀ hc₁ hl₀ hl₁ hd₀ hd₁
  have hle : c₀ ≤ 0 := by
    refine ge_of_tendsto h0 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h1 := (h s hs).1
    have h2 := (hpos s hs).2.2.1
    linarith
  linarith

end CollinearScattering.GapComparison
