import CollinearScattering.PoincareMiranda
import CollinearScattering.Statement

/-!
# A regular preimage gives a box of physical targets: the topological reduction

The topological part of the matching at a regular member. The dynamical inputs (uniform
parametric shadowing along the trimmed chain) appear as hypotheses.

## Coordinates

A box `Icc a b` in `Fin n → ℝ`, split by a predicate `out`. The coordinates with `¬ out i` are
matching unknowns whose residuals `F x i` have Poincaré-Miranda face signs. The coordinates with
`out i` are outcome coordinates, and one of them, `ia`, is the chain parameter. The outcome is
described in a fixed chart `coord` of the outgoing velocities:

* on a shape coordinate (`out i`, `i ≠ ia`) the nominal outcome `nom x i` is within `ε₁` of `x i`;
* on the angle coordinate the nominal outcome is within `ε₁` of `f (x ia)`, with `f` the rotation
  along the chain (any continuous function: plateaus and reversals are allowed);
* the actual outcome `G x` of a matched point is within `ε₂` of the nominal one.

## Results

* `scatters_of_regular_box`: every target whose chart coordinates lie at distance `ε₁ + ε₂` inside
  the faces (angle faces `f (a ia)`, `f (b ia)`) scatters from the fixed beam.
* `scatters_of_rotation_window`: the same, with the angle faces produced by the rotation window
  from any bracket `f (a ia) ≤ l < u ≤ f (b ia)`. All estimates and the physical premise are
  needed only where the nominal angle lies in `[l, u]`, but on the whole chain range
  `[a ia, b ia]` (the window may be long, since `f` may have a long plateau).
* `affine_reparam_error`, `angle_correction_error`: from a pointwise derivative at a regular point
  (no inverse function theorem, no continuity of the derivative), the affine reparametrization of
  the section by target coordinates makes the nominal outcome an approximate identity, with
  error `η r` on boxes of radius `r`. These supply `nom` with `ε₁ = η r` while the face margin is
  of order `r`.
-/

open Set

namespace CollinearScattering.RegularPreimageBox

open CollinearScattering.Brouwer

/-! ## Matched face boxes -/

/-- Exact matches in the closed trial box. -/
def mset {n : ℕ} (a b : Fin n → ℝ) (out : Fin n → Prop)
    (F : (Fin n → ℝ) → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ Icc a b | ∀ j, ¬out j → F x j = 0}

/-- A terminal observable needs its face signs only on the exact matches of the earlier
equations. -/
theorem face_box {n : ℕ} {a b y : Fin n → ℝ}
    (hab : ∀ i, a i < b i) (out : Fin n → Prop) [DecidablePred out]
    {F G : (Fin n → ℝ) → Fin n → ℝ}
    (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (low : ∀ x ∈ Icc a b, ∀ i, ¬out i → x i = a i → F x i ≤ 0)
    (high : ∀ x ∈ Icc a b, ∀ i, ¬out i → x i = b i → 0 ≤ F x i)
    (outLow : ∀ x ∈ Icc a b, (∀ j, ¬out j → F x j = 0) →
      ∀ i, out i → x i = a i → G x i ≤ y i)
    (outHigh : ∀ x ∈ Icc a b, (∀ j, ¬out j → F x j = 0) →
      ∀ i, out i → x i = b i → y i ≤ G x i) :
    ∃ x ∈ Icc a b, (∀ j, ¬out j → F x j = 0) ∧ ∀ i, out i → G x i = y i := by
  let H (x : Fin n → ℝ) (i : Fin n) := if out i then
    min (x i - a i) (max (x i - b i) (G x i - y i)) else F x i
  have hH : ContinuousOn H (Icc a b) := by
    apply continuousOn_pi.mpr
    intro i
    by_cases hi : out i
    · simp only [H, if_pos hi]
      exact ((continuous_apply i).continuousOn.sub continuousOn_const).inf
        (((continuous_apply i).continuousOn.sub continuousOn_const).sup
          (((continuous_apply i).comp_continuousOn hG).sub continuousOn_const))
    · simp only [H, if_neg hi]
      exact (continuous_apply i).comp_continuousOn hF
  obtain ⟨x,hx,hzero⟩ := poincare_miranda_box hab hH (fun x hx i h => by
    by_cases hi : out i
    · simp only [H, if_pos hi, h, sub_self]
      exact min_le_left _ _
    · simpa only [H, if_neg hi] using low x hx i hi h) (fun x hx i h => by
    by_cases hi : out i
    · simp only [H, if_pos hi, h, sub_self]
      exact le_min (sub_nonneg.mpr (hab i).le) (le_max_left _ _)
    · simpa only [H, if_neg hi] using high x hx i hi h)
  have hm (j) (hj : ¬out j) : F x j = 0 := by
    simpa only [H, if_neg hj, Pi.zero_apply] using congrFun hzero j
  refine ⟨x,hx,hm,fun i hi => ?_⟩
  have h := congrFun hzero i
  simp only [H, if_pos hi, Pi.zero_apply] at h
  rcases lt_trichotomy (G x i) (y i) with hneg | heq | hpos
  · have hb : x i < b i := lt_of_le_of_ne (hx.2 i) (fun hb =>
      (not_le_of_gt hneg) (outHigh x hx hm i hi hb))
    have : min (x i - a i) (max (x i - b i) (G x i - y i)) < 0 :=
      lt_of_le_of_lt (min_le_right _ _) (max_lt (sub_neg.mpr hb) (sub_neg.mpr hneg))
    exact (this.ne h).elim
  · exact heq
  · have ha : a i < x i := lt_of_le_of_ne (hx.1 i) (fun ha =>
      (not_le_of_gt hpos) (outLow x hx hm i hi ha.symm))
    have : 0 < min (x i - a i) (max (x i - b i) (G x i - y i)) :=
      lt_min (sub_pos.mpr ha) (lt_of_lt_of_le (sub_pos.mpr hpos) (le_max_right _ _))
    exact (this.ne' h).elim

/-- The endpoint is defined and continuous only on the matches; Tietze extension. -/
theorem face_box_on_matches {n : ℕ} {a b y : Fin n → ℝ}
    (hab : ∀ i, a i < b i) (out : Fin n → Prop) [DecidablePred out]
    {F : (Fin n → ℝ) → Fin n → ℝ} (hF : ContinuousOn F (Icc a b))
    (G : C(mset a b out F, Fin n → ℝ))
    (low : ∀ x ∈ Icc a b, ∀ i, ¬out i → x i = a i → F x i ≤ 0)
    (high : ∀ x ∈ Icc a b, ∀ i, ¬out i → x i = b i → 0 ≤ F x i)
    (outLow : ∀ x : mset a b out F, ∀ i, out i → x.val i = a i → G x i ≤ y i)
    (outHigh : ∀ x : mset a b out F, ∀ i, out i → x.val i = b i → y i ≤ G x i) :
    ∃ x : mset a b out F, ∀ i, out i → G x i = y i := by
  let mask (x : Fin n → ℝ) (i : Fin n) := if out i then (0 : ℝ) else F x i
  have hc : ContinuousOn mask (Icc a b) := by
    apply continuousOn_pi.mpr
    intro i
    by_cases hi : out i
    · simp only [mask, if_pos hi]; exact continuousOn_const
    · simp only [mask, if_neg hi]
      exact (continuous_apply i).comp_continuousOn hF
  have hs : IsClosed (mset a b out F) := by
    have hset : mset a b out F = {x ∈ Icc a b | mask x = 0} := by
      ext x
      constructor
      · rintro ⟨hx,hm⟩
        refine ⟨hx,funext fun i => ?_⟩
        by_cases hi : out i <;> simp [mask, hi, hm]
      · rintro ⟨hx,hm⟩
        exact ⟨hx,fun i hi => by simpa only [mask, if_neg hi, Pi.zero_apply] using congrFun hm i⟩
    rw [hset]
    exact isClosed_Icc.isClosed_eq hc continuousOn_const
  let compG (i : Fin n) : C(mset a b out F, ℝ) :=
    ⟨fun x => G x i, (continuous_apply i).comp G.continuous⟩
  choose extG agree using fun i => (compG i).exists_restrict_eq hs
  have eqG (x : mset a b out F) (i : Fin n) : extG i x = G x i :=
    DFunLike.congr_fun (agree i) x
  obtain ⟨x,hx,hm,hy⟩ := face_box hab out hF
    (G := fun x i => extG i x) (continuous_pi (fun i => (extG i).continuous)).continuousOn
    low high (fun x hx hm i hi h => (eqG ⟨x,hx,hm⟩ i).trans_le (outLow ⟨x,hx,hm⟩ i hi h))
    (fun x hx hm i hi h => (outHigh ⟨x,hx,hm⟩ i hi h).trans_eq (eqG ⟨x,hx,hm⟩ i).symm)
  exact ⟨⟨x,hx,hm⟩,fun i hi => (eqG ⟨x,hx,hm⟩ i).symm.trans (hy i hi)⟩

/-- Matched face tests give physical scattering. -/
theorem scatters_of_faces {n k : ℕ} {a b lo hi : Fin n → ℝ}
    (hab : ∀ i, a i < b i) (out : Fin n → Prop) [DecidablePred out]
    {F : (Fin n → ℝ) → Fin n → ℝ} (hF : ContinuousOn F (Icc a b))
    (G : C(mset a b out F, Fin n → ℝ))
    (low : ∀ x ∈ Icc a b, ∀ i, ¬out i → x i = a i → F x i ≤ 0)
    (high : ∀ x ∈ Icc a b, ∀ i, ¬out i → x i = b i → 0 ≤ F x i)
    (outLow : ∀ x : mset a b out F, ∀ i, out i → x.val i = a i → G x i ≤ lo i)
    (outHigh : ∀ x : mset a b out F, ∀ i, out i → x.val i = b i → hi i ≤ G x i)
    {grav : ℝ} {m : Fin k → ℝ} {incoming : Fin k → Pt} {W : Set (Fin k → Pt)}
    (coord : (Fin k → Pt) → Fin n → ℝ)
    (separates : ∀ u ∈ W, ∀ v ∈ W, (∀ i, out i → coord u i = coord v i) → u = v)
    (physical : ∀ x : mset a b out F, ∃ v ∈ W, Scatters grav m incoming v ∧
      ∀ i, out i → coord v i = G x i)
    {target : Fin k → Pt} (ht : target ∈ W)
    (withinBox : ∀ i, out i → coord target i ∈ Icc (lo i) (hi i)) :
    Scatters grav m incoming target := by
  obtain ⟨x,hx⟩ := face_box_on_matches hab out hF G low high
    (fun x i h hx => (outLow x i h hx).trans (withinBox i h).1)
    (fun x i h hx => (withinBox i h).2.trans (outHigh x i h hx))
  obtain ⟨v,hv,hs,hG⟩ := physical x
  rwa [← separates v hv target ht (fun i h => (hG i h).trans (hx i h))]

/-! ## The rotation window -/

/-- A prescribed range of rotations is crossed inside that range (`exists_rotation_window`). -/
theorem rotation_window {f : ℝ → ℝ} {a b l u : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hl : f a ≤ l) (hlu : l < u) (hu : u ≤ f b) :
    ∃ s t, a ≤ s ∧ s < t ∧ t ≤ b ∧ f s = l ∧ f t = u ∧
      MapsTo f (Icc s t) (Icc l u) := by
  have compactLevel {a' b' y : ℝ} (h : ContinuousOn f (Icc a' b')) :
      IsCompact (Icc a' b' ∩ f ⁻¹' {y}) :=
    isCompact_Icc.of_isClosed_subset
      (h.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc hab hf ⟨hl.trans hlu.le, hu⟩
  obtain ⟨t, ht⟩ := (compactLevel (y := u) hf).exists_isLeast ⟨z, hz, he⟩
  obtain ⟨⟨hat, htb⟩, hft : f t = u⟩ := ht.1
  have hftc := hf.mono (Icc_subset_Icc le_rfl htb)
  obtain ⟨w, hw, hew⟩ := intermediate_value_Icc hat hftc ⟨hl, hlu.le.trans_eq hft.symm⟩
  obtain ⟨s, hs⟩ := (compactLevel (y := l) hftc).exists_isGreatest ⟨w, hw, hew⟩
  obtain ⟨⟨has, hst⟩, hfs : f s = l⟩ := hs.1
  refine ⟨s, t, has, lt_of_le_of_ne hst (fun e => hlu.ne (hfs.symm.trans ((congrArg f e).trans hft))),
    htb, hfs, hft, ?_⟩
  intro x hx
  constructor
  · by_contra! h
    have hc := hf.mono (Icc_subset_Icc (has.trans hx.1) htb)
    obtain ⟨w', hw', he'⟩ := intermediate_value_Icc hx.2 hc ⟨h.le, hlu.le.trans_eq hft.symm⟩
    have hws := hs.2 (show w' ∈ Icc a t ∩ f ⁻¹' {l} from
      ⟨⟨(has.trans hx.1).trans hw'.1, hw'.2⟩, he'⟩)
    exact h.ne ((congrArg f (le_antisymm hw'.1 (hws.trans hx.1))).trans he')
  · by_contra! h
    have hc := hf.mono (Icc_subset_Icc le_rfl (hx.2.trans htb))
    obtain ⟨z', hz', he'⟩ := intermediate_value_Icc (has.trans hx.1) hc ⟨hl.trans hlu.le, h.le⟩
    have htz := ht.2 (show z' ∈ Icc a b ∩ f ⁻¹' {u} from
      ⟨⟨hz'.1, hz'.2.trans (hx.2.trans htb)⟩, he'⟩)
    exact h.ne (he'.symm.trans (congrArg f (le_antisymm hz'.2 (hx.2.trans htz))))

/-! ## The approximate identity box with one angle coordinate -/

/-- **A regular box of targets.** Matching residuals `F` with face signs, an outcome `G`
continuous on the matches, a nominal outcome that is the identity on the shape coordinates and
`f` of the chain parameter on the angle coordinate `ia` up to `ε₁`, and an actual outcome within
`ε₂` of the nominal one on the matches. Every target in `W` whose chart coordinates lie
`ε₁ + ε₂` inside the faces is attained by scattering from the fixed beam. -/
theorem scatters_of_regular_box {n k : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (out : Fin n → Prop) [DecidablePred out] (ia : Fin n)
    {F : (Fin n → ℝ) → Fin n → ℝ} (hF : ContinuousOn F (Icc a b))
    (low : ∀ x ∈ Icc a b, ∀ i, ¬out i → x i = a i → F x i ≤ 0)
    (high : ∀ x ∈ Icc a b, ∀ i, ¬out i → x i = b i → 0 ≤ F x i)
    {G nom : (Fin n → ℝ) → Fin n → ℝ} (hG : ContinuousOn G (mset a b out F))
    {f : ℝ → ℝ} {ε₁ ε₂ : ℝ}
    (nomShape : ∀ x ∈ Icc a b, ∀ i, out i → i ≠ ia → |nom x i - x i| ≤ ε₁)
    (nomAngle : ∀ x ∈ Icc a b, |nom x ia - f (x ia)| ≤ ε₁)
    (err : ∀ x ∈ mset a b out F, ∀ i, out i → |G x i - nom x i| ≤ ε₂)
    {grav : ℝ} {m : Fin k → ℝ} {incoming : Fin k → Pt} {W : Set (Fin k → Pt)}
    (coord : (Fin k → Pt) → Fin n → ℝ)
    (separates : ∀ u ∈ W, ∀ v ∈ W, (∀ i, out i → coord u i = coord v i) → u = v)
    (physical : ∀ x ∈ mset a b out F, ∃ v ∈ W, Scatters grav m incoming v ∧
      ∀ i, out i → coord v i = G x i)
    {target : Fin k → Pt} (ht : target ∈ W)
    (shapeIn : ∀ i, out i → i ≠ ia →
      a i + (ε₁ + ε₂) ≤ coord target i ∧ coord target i ≤ b i - (ε₁ + ε₂))
    (angleIn : f (a ia) + (ε₁ + ε₂) ≤ coord target ia ∧
      coord target ia ≤ f (b ia) - (ε₁ + ε₂)) :
    Scatters grav m incoming target := by
  classical
  let lo : Fin n → ℝ := fun i => if i = ia then f (a ia) + (ε₁ + ε₂) else a i + (ε₁ + ε₂)
  let hi : Fin n → ℝ := fun i => if i = ia then f (b ia) - (ε₁ + ε₂) else b i - (ε₁ + ε₂)
  let G' : C(mset a b out F, Fin n → ℝ) := ⟨(mset a b out F).restrict G, hG.restrict⟩
  refine scatters_of_faces hab out hF G' low high (lo := lo) (hi := hi) ?_ ?_ coord separates
    (fun x => physical x.1 x.2) ht ?_
  · intro x i hi' hxa
    have h1 := abs_le.mp (err x.1 x.2 i hi')
    show G x.1 i ≤ lo i
    by_cases h : i = ia
    · subst h
      have h2 := abs_le.mp (nomAngle x.1 x.2.1)
      rw [hxa] at h2
      simp only [lo, if_pos rfl]
      linarith [h1.2, h2.2]
    · have h2 := abs_le.mp (nomShape x.1 x.2.1 i hi' h)
      rw [hxa] at h2
      simp only [lo, if_neg h]
      linarith [h1.2, h2.2]
  · intro x i hi' hxb
    have h1 := abs_le.mp (err x.1 x.2 i hi')
    show hi i ≤ G x.1 i
    by_cases h : i = ia
    · subst h
      have h2 := abs_le.mp (nomAngle x.1 x.2.1)
      rw [hxb] at h2
      simp only [hi, if_pos rfl]
      linarith [h1.1, h2.1]
    · have h2 := abs_le.mp (nomShape x.1 x.2.1 i hi' h)
      rw [hxb] at h2
      simp only [hi, if_neg h]
      linarith [h1.1, h2.1]
  · intro i hi'
    by_cases h : i = ia
    · subst h
      simp only [lo, hi, if_pos rfl]
      exact angleIn
    · simp only [lo, hi, if_neg h]
      exact shapeIn i hi' h

/-- **The regular box with the angle faces from the rotation window.** All hypotheses refer to
the whole chain range `[a ia, b ia]`; the estimates, the continuity of `G` and the physical
premise are needed only at points whose nominal chain angle `f (x ia)` lies in `[l, u]`, but at
all such points of the range, however long the plateau of `f` at the target angle. -/
theorem scatters_of_rotation_window {n k : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (out : Fin n → Prop) [DecidablePred out] (ia : Fin n) (hia : out ia)
    {F : (Fin n → ℝ) → Fin n → ℝ} (hF : ContinuousOn F (Icc a b))
    (low : ∀ x ∈ Icc a b, ∀ i, ¬out i → x i = a i → F x i ≤ 0)
    (high : ∀ x ∈ Icc a b, ∀ i, ¬out i → x i = b i → 0 ≤ F x i)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (a ia) (b ia))) {l u : ℝ}
    (hl : f (a ia) ≤ l) (hlu : l < u) (hu : u ≤ f (b ia))
    {G nom : (Fin n → ℝ) → Fin n → ℝ}
    (hG : ContinuousOn G (mset a b out F ∩ {x | f (x ia) ∈ Icc l u}))
    {ε₁ ε₂ : ℝ}
    (nomShape : ∀ x ∈ Icc a b, ∀ i, out i → i ≠ ia → |nom x i - x i| ≤ ε₁)
    (nomAngle : ∀ x ∈ Icc a b, |nom x ia - f (x ia)| ≤ ε₁)
    (err : ∀ x ∈ mset a b out F, f (x ia) ∈ Icc l u → ∀ i, out i → |G x i - nom x i| ≤ ε₂)
    {grav : ℝ} {m : Fin k → ℝ} {incoming : Fin k → Pt} {W : Set (Fin k → Pt)}
    (coord : (Fin k → Pt) → Fin n → ℝ)
    (separates : ∀ u ∈ W, ∀ v ∈ W, (∀ i, out i → coord u i = coord v i) → u = v)
    (physical : ∀ x ∈ mset a b out F, f (x ia) ∈ Icc l u → ∃ v ∈ W,
      Scatters grav m incoming v ∧ ∀ i, out i → coord v i = G x i)
    {target : Fin k → Pt} (ht : target ∈ W)
    (shapeIn : ∀ i, out i → i ≠ ia →
      a i + (ε₁ + ε₂) ≤ coord target i ∧ coord target i ≤ b i - (ε₁ + ε₂))
    (angleIn : l + (ε₁ + ε₂) ≤ coord target ia ∧ coord target ia ≤ u - (ε₁ + ε₂)) :
    Scatters grav m incoming target := by
  classical
  obtain ⟨s, t, has, hst, htb, hfs, hft, hmaps⟩ := rotation_window (hab ia).le hf hl hlu hu
  let a' : Fin n → ℝ := Function.update a ia s
  let b' : Fin n → ℝ := Function.update b ia t
  have ha'ia : a' ia = s := by simp [a']
  have hb'ia : b' ia = t := by simp [b']
  have ha'ne : ∀ i, i ≠ ia → a' i = a i := fun i h => by simp [a', h]
  have hb'ne : ∀ i, i ≠ ia → b' i = b i := fun i h => by simp [b', h]
  have hab' : ∀ i, a' i < b' i := fun i => by
    by_cases h : i = ia
    · subst h; rw [ha'ia, hb'ia]; exact hst
    · rw [ha'ne i h, hb'ne i h]; exact hab i
  have hsub : Icc a' b' ⊆ Icc a b := fun x hx => by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases h : i = ia
      · subst h; exact has.trans (ha'ia ▸ hx.1 i)
      · exact (ha'ne i h) ▸ hx.1 i
    · by_cases h : i = ia
      · subst h; exact (hb'ia ▸ hx.2 i).trans htb
      · exact (hb'ne i h) ▸ hx.2 i
  have hang : ∀ x ∈ Icc a' b', f (x ia) ∈ Icc l u := fun x hx =>
    hmaps ⟨ha'ia ▸ hx.1 ia, hb'ia ▸ hx.2 ia⟩
  have hmsub : ∀ x ∈ mset a' b' out F, x ∈ mset a b out F ∧ f (x ia) ∈ Icc l u :=
    fun x hx => ⟨⟨hsub hx.1, hx.2⟩, hang x hx.1⟩
  have hnotia : ∀ i, ¬out i → i ≠ ia := fun i hi h => hi (h ▸ hia)
  refine scatters_of_regular_box hab' out ia (hF.mono hsub)
    (fun x hx i hi h => low x (hsub hx) i hi (by rw [h, ha'ne i (hnotia i hi)]))
    (fun x hx i hi h => high x (hsub hx) i hi (by rw [h, hb'ne i (hnotia i hi)]))
    (G := G) (nom := nom) (f := f)
    (hG.mono fun x hx => ⟨(hmsub x hx).1, (hmsub x hx).2⟩)
    (fun x hx => nomShape x (hsub hx)) (fun x hx => nomAngle x (hsub hx))
    (fun x hx => err x (hmsub x hx).1 (hmsub x hx).2) coord separates
    (fun x hx => physical x (hmsub x hx).1 (hmsub x hx).2) ht ?_ ?_
  · intro i hi h
    rw [ha'ne i h, hb'ne i h]
    exact shapeIn i hi h
  · rw [ha'ia, hb'ia, hfs, hft]
    exact angleIn

/-! ## The regular point: affine reparametrization from a pointwise derivative -/

/-- **Approximate identity from a pointwise derivative.** If `N` has at `p₀` an invertible
derivative `A`, then the reparametrization `z ↦ p₀ + A⁻¹ (z - N p₀)` makes `N` an approximate
identity: on the ball of radius `r ≤ r₀` about `N p₀` the error is at most `η r`. Only
`HasFDerivAt` at the single point is used. -/
theorem affine_reparam_error {k : ℕ} {N : (Fin k → ℝ) → Fin k → ℝ} {p₀ : Fin k → ℝ}
    {A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)}
    (hN : HasFDerivAt N (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) p₀) {η : ℝ} (hη : 0 < η) :
    ∃ r₀ > 0, ∀ r, 0 ≤ r → r ≤ r₀ → ∀ z, ‖z - N p₀‖ ≤ r →
      ‖N (p₀ + A.symm (z - N p₀)) - z‖ ≤ η * r := by
  set B : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) := (A.symm : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) with hBd
  set M := ‖B‖ + 1 with hMd
  have hB0 : 0 ≤ ‖B‖ := norm_nonneg _
  have hM : 0 < M := by positivity
  have hev := hN.isLittleO.def (c := η / M) (by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ / (2 * M), by positivity, fun r hr0 hr z hz => ?_⟩
  set h := A.symm (z - N p₀) with hhd
  have hBh : B (z - N p₀) = h := rfl
  have hh : ‖h‖ ≤ ‖B‖ * r := by
    rw [← hBh]
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz hB0)
  have hrδ : M * r ≤ δ / 2 := by
    have e : M * (δ / (2 * M)) = δ / 2 := by field_simp
    calc M * r ≤ M * (δ / (2 * M)) := mul_le_mul_of_nonneg_left hr hM.le
      _ = δ / 2 := e
  have hdist : dist (p₀ + h) p₀ < δ := by
    rw [dist_eq_norm, add_sub_cancel_left]
    have : ‖B‖ * r ≤ M * r := mul_le_mul_of_nonneg_right (by linarith) hr0
    linarith
  have hb := hball hdist
  simp only [add_sub_cancel_left] at hb
  have hAh : (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) h = z - N p₀ := by
    simp [hhd]
  rw [hAh] at hb
  have e : N (p₀ + h) - N p₀ - (z - N p₀) = N (p₀ + h) - z := by abel
  rw [e] at hb
  calc ‖N (p₀ + h) - z‖ ≤ η / M * ‖h‖ := hb
    _ ≤ η / M * (M * r) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hr0)
    _ = η * r := by field_simp

/-- **The corrected angle.** With the shape map `Sh` regular at `s₀` and the angle offset `g`
differentiable at `s₀`, the angle corrected by the linear term `Lg A⁻¹ (Sh s - Sh s₀)` is
constant up to `η r` on the reparametrized `r`-ball, and the shape is the identity up to `η r`.
This is the triangular change of outcome chart at a regular point. -/
theorem angle_correction_error {k : ℕ} {Sh : (Fin k → ℝ) → Fin k → ℝ} {g : (Fin k → ℝ) → ℝ}
    {s₀ : Fin k → ℝ} {A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)} {Lg : (Fin k → ℝ) →L[ℝ] ℝ}
    (hSh : HasFDerivAt Sh (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) s₀) (hg : HasFDerivAt g Lg s₀)
    {η : ℝ} (hη : 0 < η) :
    ∃ r₀ > 0, ∀ r, 0 ≤ r → r ≤ r₀ → ∀ z, ‖z - Sh s₀‖ ≤ r →
      ‖Sh (s₀ + A.symm (z - Sh s₀)) - z‖ ≤ η * r ∧
      |g (s₀ + A.symm (z - Sh s₀)) - Lg (A.symm (Sh (s₀ + A.symm (z - Sh s₀)) - Sh s₀))
        - g s₀| ≤ η * r := by
  set B : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) := (A.symm : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) with hBd
  have hB0 : 0 ≤ ‖B‖ := norm_nonneg _
  have hL0 : 0 ≤ ‖Lg‖ := norm_nonneg _
  set K := ‖Lg‖ * ‖B‖ + 1 with hKd
  have hK1 : 1 ≤ K := by have := mul_nonneg hL0 hB0; linarith
  have hK : 0 < K := by linarith
  set M := ‖B‖ + 1 with hMd
  have hM : 0 < M := by positivity
  obtain ⟨r₁, hr₁, H₁⟩ := affine_reparam_error hSh (η := η / (2 * K)) (by positivity)
  have hev := hg.isLittleO.def (c := η / (2 * M)) (by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min r₁ (δ / (2 * M)), lt_min hr₁ (by positivity), fun r hr0 hr z hz => ?_⟩
  have hr1 : r ≤ r₁ := hr.trans (min_le_left _ _)
  have hr2 : r ≤ δ / (2 * M) := hr.trans (min_le_right _ _)
  have hS := H₁ r hr0 hr1 z hz
  set h := A.symm (z - Sh s₀) with hhd
  set s := s₀ + h with hsd
  have hBh : B (z - Sh s₀) = h := rfl
  have hh : ‖h‖ ≤ ‖B‖ * r := by
    rw [← hBh]
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz hB0)
  have hhM : ‖h‖ ≤ M * r := hh.trans (mul_le_mul_of_nonneg_right (by linarith) hr0)
  have hrδ : M * r < δ := by
    have e : M * (δ / (2 * M)) = δ / 2 := by field_simp
    have := mul_le_mul_of_nonneg_left hr2 hM.le
    linarith
  have hdist : dist s s₀ < δ := by
    rw [hsd, dist_eq_norm, add_sub_cancel_left]
    linarith
  have hb := hball hdist
  simp only [hsd, add_sub_cancel_left, Real.norm_eq_abs] at hb
  refine ⟨hS.trans (mul_le_mul_of_nonneg_right ?_ hr0), ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hlin : Lg h = Lg (A.symm (Sh s - Sh s₀)) + Lg (B (z - Sh s)) := by
    rw [← map_add Lg]
    congr 1
    show A.symm (z - Sh s₀) = A.symm (Sh s - Sh s₀) + A.symm (z - Sh s)
    rw [← map_add A.symm]
    congr 1
    abel
  have hY : |Lg (B (z - Sh s))| ≤ ‖Lg‖ * ‖B‖ * (η / (2 * K) * r) := by
    rw [← Real.norm_eq_abs]
    calc ‖Lg (B (z - Sh s))‖ ≤ ‖Lg‖ * ‖B (z - Sh s)‖ := Lg.le_opNorm _
      _ ≤ ‖Lg‖ * (‖B‖ * ‖z - Sh s‖) :=
          mul_le_mul_of_nonneg_left (B.le_opNorm _) hL0
      _ ≤ ‖Lg‖ * (‖B‖ * (η / (2 * K) * r)) := by
          apply mul_le_mul_of_nonneg_left _ hL0
          apply mul_le_mul_of_nonneg_left _ hB0
          rw [norm_sub_rev]; exact hS
      _ = ‖Lg‖ * ‖B‖ * (η / (2 * K) * r) := by ring
  have hY' : ‖Lg‖ * ‖B‖ * (η / (2 * K) * r) ≤ η * r / 2 := by
    have e : ‖Lg‖ * ‖B‖ * (η / (2 * K) * r) = (‖Lg‖ * ‖B‖ / K) * (η * r / 2) := by
      field_simp
    rw [e]
    have hq : ‖Lg‖ * ‖B‖ / K ≤ 1 := by
      rw [div_le_one hK]; linarith
    have : 0 ≤ η * r / 2 := by positivity
    nlinarith
  have hX : |g s - g s₀ - Lg h| ≤ η * r / 2 := by
    calc |g s - g s₀ - Lg h| ≤ η / (2 * M) * ‖h‖ := hb
      _ ≤ η / (2 * M) * (M * r) := mul_le_mul_of_nonneg_left hhM (by positivity)
      _ = η * r / 2 := by field_simp
  have e : g s - Lg (A.symm (Sh s - Sh s₀)) - g s₀ = (g s - g s₀ - Lg h) + Lg (B (z - Sh s)) := by
    rw [hlin]; ring
  rw [e]
  calc |(g s - g s₀ - Lg h) + Lg (B (z - Sh s))|
      ≤ |g s - g s₀ - Lg h| + |Lg (B (z - Sh s))| := abs_add_le _ _
    _ ≤ η * r / 2 + η * r / 2 := add_le_add hX (hY.trans hY')
    _ = η * r := by ring

end CollinearScattering.RegularPreimageBox
