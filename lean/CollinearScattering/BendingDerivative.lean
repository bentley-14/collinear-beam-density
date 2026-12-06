import CollinearScattering.EntryChart
import CollinearScattering.EulerBendingPassage

/-!
# The derivative of the bending coordinates along the beam, at every time

`EntryChart.lean` proves that a Jacobi field of the beam with a nonzero transverse part at the
final time `0` of the half-line has, at every time `t ≤ 0`, a nonzero derivative of the bending
coordinates `(y, b, d)` (`beam_bending_ne_zero`). In the application the field is prescribed at
an early time and the nondegeneracy is needed at a late time. This file removes the
restriction: it is enough that the transverse part is not identically zero.

* `not_rotation_past'`, `transverse_part_not_rotation'`: a transverse field, not identically
  zero, whose velocity tends to zero in the past, is at no time an infinitesimal rotation of
  the motion.
* `beam_bending_ne_zero'`: the three numerators of the derivatives of `(y, b, d)` do not vanish
  simultaneously, at every time `t ≤ 0`.
* `wronskian_const_past`, `transverse_wronskian_const`, `transverse_wronskian_const_unit`: the
  first variation of the angular momentum is constant on the half-line.
* `beam_bending_plane_ne_zero'`, `beam_bending_plane_ne_zero_unit`: with zero first variation
  of the angular momentum, the two numerators for `y` and `d` do not vanish simultaneously.
* `hasDerivAt_bending_variation`: the derivatives at `ε = 0` of the reduced coordinates
  `y, b, d` of the physical state with positions `x k • e + ε • Y k` and velocities
  `x' k • e + ε • Y' k`, where `e` is the first coordinate axis.
* `reduced_bending_plane_ne_zero`, `reduced_bending_frame_ne_zero`,
  `reduced_bending_plane_ne_zero_unit`: along the beam these derivatives of `(y, d)` are not
  both zero, and their image under the frame of `EulerBendingPassage.lean` is nonzero.
-/

namespace CollinearScattering

open Reduced TransverseJacobi Filter Topology Set

/-! ## Transverse fields that are not identically zero -/

section transverse

variable {n : ℕ}

/-- **A transverse field that is not identically zero is never a rotation.** The statement of
`not_rotation_past`, with the field (or its velocity) nonzero at some time `s ≤ 0` instead of
at time `0`. -/
theorem not_rotation_past' {G : ℝ} {m : Fin n → ℝ} {x x' y y' : ℝ → Fin n → ℝ}
    (hx : ∀ t ≤ 0, HasDerivAt x (x' t) t)
    (hx' : ∀ t ≤ 0, HasDerivAt x' (fun i => -pairLap G m (x t) (x t) i) t)
    (hy : ∀ t ≤ 0, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≤ 0, HasDerivAt y' (fun i => -pairLap G m (x t) (y t) i) t)
    (hd : ∀ t ≤ 0, ∀ i j, i ≠ j → x t i ≠ x t j)
    {a : Fin n → ℝ} (ha : a ≠ 0) (hxa : Tendsto x' atBot (𝓝 a))
    (hyl : Tendsto y' atBot (𝓝 0)) (hne : ∃ s ≤ 0, y s ≠ 0 ∨ y' s ≠ 0) :
    ∀ t ≤ 0, ∀ α : ℝ, ¬(y t = α • x t ∧ y' t = α • x' t) := by
  intro t ht α hrot
  by_cases h0 : y 0 ≠ 0 ∨ y' 0 ≠ 0
  · exact not_rotation_past (G := G) (m := m) hx hx' hy hy' hd ha hxa hyl h0 t ht α hrot
  · -- the field vanishes with its velocity at time `0`, hence at all earlier times
    have h1 : y 0 = 0 := by
      by_contra h
      exact h0 (Or.inl h)
    have h2 : y' 0 = 0 := by
      by_contra h
      exact h0 (Or.inr h)
    have hxc : ContinuousOn x (Iic 0) := fun s hs => (hx s hs).continuousAt.continuousWithinAt
    have hz := eq_zero_of_final (G := G) (m := m) (x := x) (z := y) (z' := y') (t₀ := 0)
      hxc hd hy hy' h1 h2
    obtain ⟨s, hs, hs'⟩ := hne
    rcases hs' with h | h
    · exact h (hz s hs).1
    · exact h (hz s hs).2

/-- The components in a fixed direction of a differentiable curve of configurations. -/
theorem hasDerivAt_inner_components {f : Pt} {Z : ℝ → Fin n → Pt} {Z' : Fin n → Pt} {t : ℝ}
    (hZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun t => fun k => (inner ℝ f (Z t k) : ℝ)) (fun k => (inner ℝ f (Z' k) : ℝ)) t := by
  refine hasDerivAt_pi.mpr fun k => ?_
  exact (innerSL ℝ f).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp hZ k)

/-- The transverse components of a Jacobi field of Newton's equations along a motion on a line
satisfy the transverse linear equation. -/
theorem hasDerivAt_transverse_part {G : ℝ} {m : Fin n → ℝ} {x : ℝ → Fin n → ℝ}
    {Y Y' : ℝ → Fin n → Pt} {e f : Pt} (he : ‖e‖ = 1) (hef : (inner ℝ e f : ℝ) = 0) {t : ℝ}
    (hY : HasDerivAt Y (Y' t) t)
    (hY' : HasDerivAt Y' (accelD G m (fun k => x t k • e) (Y t)) t) :
    HasDerivAt (fun t => fun k => (inner ℝ f (Y t k) : ℝ)) (fun k => (inner ℝ f (Y' t k) : ℝ)) t ∧
    HasDerivAt (fun t => fun k => (inner ℝ f (Y' t k) : ℝ))
      (fun i => -pairLap G m (x t) (fun k => (inner ℝ f (Y t k) : ℝ)) i) t := by
  refine ⟨hasDerivAt_inner_components hY, ?_⟩
  have h1 := hasDerivAt_inner_components (f := f) hY'
  have e1 : (fun k => (inner ℝ f (accelD G m (fun k => x t k • e) (Y t) k) : ℝ))
      = fun i => -pairLap G m (x t) (fun k => (inner ℝ f (Y t k) : ℝ)) i :=
    funext fun k => inner_accelD_perp G m (x t) (Y t) he hef k
  rw [e1] at h1
  exact h1

/-- If the velocity of a field tends to zero in the past, so do its transverse components. -/
theorem tendsto_transverse_part {f : Pt} {Y' : ℝ → Fin n → Pt}
    (hYl : Tendsto Y' atBot (𝓝 0)) :
    Tendsto (fun t => fun k => (inner ℝ f (Y' t k) : ℝ)) atBot (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun k => ?_
  have h1 : Tendsto (fun t => Y' t k) atBot (𝓝 0) := by
    simpa using tendsto_pi_nhds.mp hYl k
  have h2 := ((innerSL ℝ f).continuous.tendsto 0).comp h1
  simpa [Function.comp_def] using h2

/-- **The transverse part of a Jacobi field of the beam is never a rotation**, if it is not
identically zero. The statement of `transverse_part_not_rotation` with the transverse part
nonzero at some time `s ≤ 0` instead of at time `0`. -/
theorem transverse_part_not_rotation' {G : ℝ} {m : Fin n → ℝ} {x x' : ℝ → Fin n → ℝ}
    {Y Y' : ℝ → Fin n → Pt} {e f : Pt} (he : ‖e‖ = 1) (hef : (inner ℝ e f : ℝ) = 0)
    (hx : ∀ t ≤ 0, HasDerivAt x (x' t) t)
    (hx' : ∀ t ≤ 0, HasDerivAt x' (fun i => -pairLap G m (x t) (x t) i) t)
    (hd : ∀ t ≤ 0, ∀ i j, i ≠ j → x t i ≠ x t j)
    {a : Fin n → ℝ} (ha : a ≠ 0) (hxa : Tendsto x' atBot (𝓝 a))
    (hY : ∀ t ≤ 0, HasDerivAt Y (Y' t) t)
    (hY' : ∀ t ≤ 0, HasDerivAt Y' (accelD G m (fun k => x t k • e) (Y t)) t)
    (hYl : Tendsto Y' atBot (𝓝 0))
    (hne : ∃ s ≤ 0, ∃ k, (inner ℝ f (Y s k) : ℝ) ≠ 0) :
    ∀ t ≤ 0, ∀ α : ℝ, ¬((∀ k, (inner ℝ f (Y t k) : ℝ) = α * x t k) ∧
      (∀ k, (inner ℝ f (Y' t k) : ℝ) = α * x' t k)) := by
  obtain ⟨s, hs, k₀, hk₀⟩ := hne
  have key := not_rotation_past' (G := G) (m := m) (x := x) (x' := x')
    (y := fun t => fun k => (inner ℝ f (Y t k) : ℝ))
    (y' := fun t => fun k => (inner ℝ f (Y' t k) : ℝ)) hx hx'
    (fun t ht => (hasDerivAt_transverse_part he hef (hY t ht) (hY' t ht)).1)
    (fun t ht => (hasDerivAt_transverse_part he hef (hY t ht) (hY' t ht)).2) hd ha hxa
    (tendsto_transverse_part hYl) ⟨s, hs, Or.inl fun h => hk₀ (congrFun h k₀)⟩
  intro t ht α ⟨h1, h2⟩
  exact key t ht α ⟨funext fun k => by simpa using h1 k, funext fun k => by simpa using h2 k⟩

/-- **The Wronskian is constant on the past half-line.** -/
theorem wronskian_const_past {G : ℝ} {m : Fin n → ℝ} {x x' y y' : ℝ → Fin n → ℝ}
    (hx : ∀ t ≤ 0, HasDerivAt x (x' t) t)
    (hx' : ∀ t ≤ 0, HasDerivAt x' (fun i => -pairLap G m (x t) (x t) i) t)
    (hy : ∀ t ≤ 0, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≤ 0, HasDerivAt y' (fun i => -pairLap G m (x t) (y t) i) t) :
    ∀ s ≤ 0, ∀ t ≤ 0,
      wronskian m (x t) (x' t) (y t) (y' t) = wronskian m (x s) (x' s) (y s) (y' s) := by
  have key : ∀ s t : ℝ, s ≤ t → t ≤ 0 →
      wronskian m (x t) (x' t) (y t) (y' t) = wronskian m (x s) (x' s) (y s) (y' s) := by
    intro s t hst ht
    have hd : ∀ u ∈ Icc s t,
        HasDerivAt (fun t => wronskian m (x t) (x' t) (y t) (y' t)) 0 u := fun u hu =>
      hasDerivAt_wronskian (hx u (hu.2.trans ht)) (hx' u (hu.2.trans ht))
        (hy u (hu.2.trans ht)) (hy' u (hu.2.trans ht))
    exact constant_of_has_deriv_right_zero
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt) t (right_mem_Icc.mpr hst)
  intro s hs t ht
  rcases le_total s t with h | h
  · exact key s t h ht
  · exact (key t s h hs).symm

/-- **The first variation of the angular momentum of a Jacobi field is constant.** Along a
motion on a line, the mass weighted Wronskian of the motion and the transverse part of a Jacobi
field of Newton's equations takes the same value at all times `t ≤ 0`. -/
theorem transverse_wronskian_const {G : ℝ} {m : Fin n → ℝ} {x x' : ℝ → Fin n → ℝ}
    {Y Y' : ℝ → Fin n → Pt} {e f : Pt} (he : ‖e‖ = 1) (hef : (inner ℝ e f : ℝ) = 0)
    (hx : ∀ t ≤ 0, HasDerivAt x (x' t) t)
    (hx' : ∀ t ≤ 0, HasDerivAt x' (fun i => -pairLap G m (x t) (x t) i) t)
    (hY : ∀ t ≤ 0, HasDerivAt Y (Y' t) t)
    (hY' : ∀ t ≤ 0, HasDerivAt Y' (accelD G m (fun k => x t k • e) (Y t)) t) :
    ∀ s ≤ 0, ∀ t ≤ 0,
      ∑ k, m k * (x t k * (inner ℝ f (Y' t k) : ℝ) - x' t k * (inner ℝ f (Y t k) : ℝ))
        = ∑ k, m k * (x s k * (inner ℝ f (Y' s k) : ℝ) - x' s k * (inner ℝ f (Y s k) : ℝ)) :=
  wronskian_const_past (G := G) (m := m) (x := x) (x' := x')
    (y := fun t => fun k => (inner ℝ f (Y t k) : ℝ))
    (y' := fun t => fun k => (inner ℝ f (Y' t k) : ℝ)) hx hx'
    (fun t ht => (hasDerivAt_transverse_part he hef (hY t ht) (hY' t ht)).1)
    (fun t ht => (hasDerivAt_transverse_part he hef (hY t ht) (hY' t ht)).2)

/-- The same for unit masses, without weights: the quantity of the hypothesis `hW` of
`bending_plane_ne_zero`. -/
theorem transverse_wronskian_const_unit {G : ℝ} {x x' : ℝ → Fin n → ℝ}
    {Y Y' : ℝ → Fin n → Pt} {e f : Pt} (he : ‖e‖ = 1) (hef : (inner ℝ e f : ℝ) = 0)
    (hx : ∀ t ≤ 0, HasDerivAt x (x' t) t)
    (hx' : ∀ t ≤ 0, HasDerivAt x' (fun i => -pairLap G (fun _ => 1) (x t) (x t) i) t)
    (hY : ∀ t ≤ 0, HasDerivAt Y (Y' t) t)
    (hY' : ∀ t ≤ 0, HasDerivAt Y' (accelD G (fun _ => 1) (fun k => x t k • e) (Y t)) t) :
    ∀ s ≤ 0, ∀ t ≤ 0,
      ∑ k, (x t k * (inner ℝ f (Y' t k) : ℝ) - x' t k * (inner ℝ f (Y t k) : ℝ))
        = ∑ k, (x s k * (inner ℝ f (Y' s k) : ℝ) - x' s k * (inner ℝ f (Y s k) : ℝ)) := by
  intro s hs t ht
  have h := transverse_wronskian_const (G := G) (m := fun _ => 1) (x := x) (x' := x') (Y := Y)
    (Y' := Y') (f := f) he hef hx hx' hY hY' s hs t ht
  simpa only [one_mul] using h

end transverse

/-! ## The bending numerators at every time -/

/-- **A transverse variation of the beam bends the reduced state, at every time.** The
statement of `beam_bending_ne_zero`, assuming only that the transverse part of the Jacobi field
is not identically zero: it is nonzero at some time `s ≤ 0`. Then at every time `t ≤ 0` the
numerators of the derivatives of the three bending coordinates do not all vanish. -/
theorem beam_bending_ne_zero' {G : ℝ} {m : Fin 3 → ℝ} {x x' : ℝ → Fin 3 → ℝ}
    {Y Y' : ℝ → Fin 3 → Pt} {e f : Pt} (he : ‖e‖ = 1) (hef : (inner ℝ e f : ℝ) = 0)
    (hx : ∀ t ≤ 0, HasDerivAt x (x' t) t)
    (hx' : ∀ t ≤ 0, HasDerivAt x' (fun i => -pairLap G m (x t) (x t) i) t)
    (hd : ∀ t ≤ 0, ∀ i j, i ≠ j → x t i ≠ x t j)
    {a : Fin 3 → ℝ} (ha : a ≠ 0) (hxa : Tendsto x' atBot (𝓝 a))
    (hY : ∀ t ≤ 0, HasDerivAt Y (Y' t) t)
    (hY' : ∀ t ≤ 0, HasDerivAt Y' (accelD G m (fun k => x t k • e) (Y t)) t)
    (hYl : Tendsto Y' atBot (𝓝 0)) (hne : ∃ s ≤ 0, ∃ k, (inner ℝ f (Y s k) : ℝ) ≠ 0)
    (hcx : ∀ t ≤ 0, ∑ k, x t k = 0) (hcx' : ∀ t ≤ 0, ∑ k, x' t k = 0)
    (hcy : ∀ t ≤ 0, ∑ k, (inner ℝ f (Y t k) : ℝ) = 0)
    (hcy' : ∀ t ≤ 0, ∑ k, (inner ℝ f (Y' t k) : ℝ) = 0) :
    ∀ t ≤ 0, ¬(J₂ (fun k => (inner ℝ f (Y t k) : ℝ)) * J₁ (x t)
          - J₂ (x t) * J₁ (fun k => (inner ℝ f (Y t k) : ℝ)) = 0 ∧
        J₁ (fun k => (inner ℝ f (Y' t k) : ℝ)) * J₁ (x t)
          - J₁ (x' t) * J₁ (fun k => (inner ℝ f (Y t k) : ℝ)) = 0 ∧
        J₂ (fun k => (inner ℝ f (Y' t k) : ℝ)) * J₁ (x t)
          - J₂ (x' t) * J₁ (fun k => (inner ℝ f (Y t k) : ℝ)) = 0) := by
  intro t ht hzero
  have hX : J₁ (x t) ≠ 0 := by
    unfold J₁
    exact mul_ne_zero b0_pos.ne' (sub_ne_zero.mpr (hd t ht 2 0 (by decide)))
  obtain ⟨α, h1, h2, h3, h4⟩ := (cross_eq_zero_iff hX).mp hzero
  have hy := (jacobi_multiple_iff (hcx t ht) (hcy t ht) α).mp ⟨h1, h2⟩
  have hy' := (jacobi_multiple_iff (hcx' t ht) (hcy' t ht) α).mp ⟨h3, h4⟩
  exact transverse_part_not_rotation' (G := G) (m := m) (x := x) (x' := x') (Y := Y) (Y' := Y')
    he hef hx hx' hd ha hxa hY hY' hYl hne t ht α ⟨hy, hy'⟩

/-- **The bending plane sees the variation, at every time.** In the situation of
`beam_bending_ne_zero'`, at every time `t ≤ 0` at which the first variation of the angular
momentum (the Wronskian of the motion and the transverse part of the field) vanishes, the
numerators of the derivatives of `y = Im ζ` and `d = Im β₂` do not both vanish. -/
theorem beam_bending_plane_ne_zero' {G : ℝ} {m : Fin 3 → ℝ} {x x' : ℝ → Fin 3 → ℝ}
    {Y Y' : ℝ → Fin 3 → Pt} {e f : Pt} (he : ‖e‖ = 1) (hef : (inner ℝ e f : ℝ) = 0)
    (hx : ∀ t ≤ 0, HasDerivAt x (x' t) t)
    (hx' : ∀ t ≤ 0, HasDerivAt x' (fun i => -pairLap G m (x t) (x t) i) t)
    (hd : ∀ t ≤ 0, ∀ i j, i ≠ j → x t i ≠ x t j)
    {a : Fin 3 → ℝ} (ha : a ≠ 0) (hxa : Tendsto x' atBot (𝓝 a))
    (hY : ∀ t ≤ 0, HasDerivAt Y (Y' t) t)
    (hY' : ∀ t ≤ 0, HasDerivAt Y' (accelD G m (fun k => x t k • e) (Y t)) t)
    (hYl : Tendsto Y' atBot (𝓝 0)) (hne : ∃ s ≤ 0, ∃ k, (inner ℝ f (Y s k) : ℝ) ≠ 0)
    (hcx : ∀ t ≤ 0, ∑ k, x t k = 0) (hcx' : ∀ t ≤ 0, ∑ k, x' t k = 0)
    (hcy : ∀ t ≤ 0, ∑ k, (inner ℝ f (Y t k) : ℝ) = 0)
    (hcy' : ∀ t ≤ 0, ∑ k, (inner ℝ f (Y' t k) : ℝ) = 0) :
    ∀ t ≤ 0,
      ∑ k, (x t k * (inner ℝ f (Y' t k) : ℝ) - x' t k * (inner ℝ f (Y t k) : ℝ)) = 0 →
      ¬(J₂ (fun k => (inner ℝ f (Y t k) : ℝ)) * J₁ (x t)
          - J₂ (x t) * J₁ (fun k => (inner ℝ f (Y t k) : ℝ)) = 0 ∧
        J₂ (fun k => (inner ℝ f (Y' t k) : ℝ)) * J₁ (x t)
          - J₂ (x' t) * J₁ (fun k => (inner ℝ f (Y t k) : ℝ)) = 0) := by
  intro t ht hW
  have hX : J₁ (x t) ≠ 0 := by
    unfold J₁
    exact mul_ne_zero b0_pos.ne' (sub_ne_zero.mpr (hd t ht 2 0 (by decide)))
  exact bending_plane_ne_zero (x := x t) (x' := x' t) (y := fun k => (inner ℝ f (Y t k) : ℝ))
    (y' := fun k => (inner ℝ f (Y' t k) : ℝ)) (hcx t ht) (hcx' t ht) (hcy t ht) (hcy' t ht) hW hX
    (beam_bending_ne_zero' (G := G) (m := m) (x := x) (x' := x') (Y := Y) (Y' := Y') he hef hx
      hx' hd ha hxa hY hY' hYl hne hcx hcx' hcy hcy' t ht)

/-- **The same for unit masses, with the angular momentum condition at one time.** For three
unit masses the first variation of the angular momentum is constant along the motion
(`transverse_wronskian_const_unit`), so it suffices that it vanishes at one time `s₀ ≤ 0`. -/
theorem beam_bending_plane_ne_zero_unit {G : ℝ} {x x' : ℝ → Fin 3 → ℝ}
    {Y Y' : ℝ → Fin 3 → Pt} {e f : Pt} (he : ‖e‖ = 1) (hef : (inner ℝ e f : ℝ) = 0)
    (hx : ∀ t ≤ 0, HasDerivAt x (x' t) t)
    (hx' : ∀ t ≤ 0, HasDerivAt x' (fun i => -pairLap G (fun _ => 1) (x t) (x t) i) t)
    (hd : ∀ t ≤ 0, ∀ i j, i ≠ j → x t i ≠ x t j)
    {a : Fin 3 → ℝ} (ha : a ≠ 0) (hxa : Tendsto x' atBot (𝓝 a))
    (hY : ∀ t ≤ 0, HasDerivAt Y (Y' t) t)
    (hY' : ∀ t ≤ 0, HasDerivAt Y' (accelD G (fun _ => 1) (fun k => x t k • e) (Y t)) t)
    (hYl : Tendsto Y' atBot (𝓝 0)) (hne : ∃ s ≤ 0, ∃ k, (inner ℝ f (Y s k) : ℝ) ≠ 0)
    (hcx : ∀ t ≤ 0, ∑ k, x t k = 0) (hcx' : ∀ t ≤ 0, ∑ k, x' t k = 0)
    (hcy : ∀ t ≤ 0, ∑ k, (inner ℝ f (Y t k) : ℝ) = 0)
    (hcy' : ∀ t ≤ 0, ∑ k, (inner ℝ f (Y' t k) : ℝ) = 0)
    {s₀ : ℝ} (hs₀ : s₀ ≤ 0)
    (hW : ∑ k, (x s₀ k * (inner ℝ f (Y' s₀ k) : ℝ) - x' s₀ k * (inner ℝ f (Y s₀ k) : ℝ)) = 0) :
    ∀ t ≤ 0,
      ¬(J₂ (fun k => (inner ℝ f (Y t k) : ℝ)) * J₁ (x t)
          - J₂ (x t) * J₁ (fun k => (inner ℝ f (Y t k) : ℝ)) = 0 ∧
        J₂ (fun k => (inner ℝ f (Y' t k) : ℝ)) * J₁ (x t)
          - J₂ (x' t) * J₁ (fun k => (inner ℝ f (Y t k) : ℝ)) = 0) := by
  intro t ht
  have hWt : ∑ k, (x t k * (inner ℝ f (Y' t k) : ℝ) - x' t k * (inner ℝ f (Y t k) : ℝ)) = 0 := by
    rw [transverse_wronskian_const_unit (G := G) (x := x) (x' := x') (Y := Y) (Y' := Y')
      (f := f) he hef hx hx' hY hY' s₀ hs₀ t ht]
    exact hW
  exact beam_bending_plane_ne_zero' (G := G) (m := fun _ => 1) (x := x) (x' := x') (Y := Y)
    (Y' := Y') he hef hx hx' hd ha hxa hY hY' hYl hne hcx hcx' hcy hcy' t ht hWt

/-! ## The coordinate axes of the plane -/

/-- The vector with complex coordinate `1` is a unit vector. -/
lemma norm_eq_one_of_toC {e : Pt} (he : toC e = 1) : ‖e‖ = 1 := by
  rw [← abs_toC, he, norm_one]

/-- The component along the vector with complex coordinate `i` is the imaginary part. -/
lemma inner_eq_toC_im {f : Pt} (hf : toC f = Complex.I) (v : Pt) :
    (inner ℝ f v : ℝ) = (toC v).im := by
  have h0 : f 0 = 0 := by
    have h := congrArg Complex.re hf
    rw [Complex.I_re] at h
    exact h
  have h1 : f 1 = 1 := by
    have h := congrArg Complex.im hf
    rw [Complex.I_im] at h
    exact h
  have h2 : (toC v).im = v 1 := rfl
  rw [h2]
  simp [PiLp.inner_apply, Fin.sum_univ_two, h0, h1]

/-- The two coordinate axes are orthogonal. -/
lemma inner_eq_zero_of_toC {e f : Pt} (he : toC e = 1) (hf : toC f = Complex.I) :
    (inner ℝ e f : ℝ) = 0 := by
  rw [real_inner_comm, inner_eq_toC_im hf, he]
  exact Complex.one_im

/-! ## The derivative of the reduced coordinates along a variation -/

lemma hasDerivAt_toC_line (u v : Pt) : HasDerivAt (fun ε : ℝ => toC (u + ε • v)) (toC v) 0 := by
  have h : HasDerivAt (fun ε : ℝ => u + ε • v) v 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    simpa using h1
  exact hasDerivAt_toC h

/-- The derivatives at `ε = 0` of the Jacobi vectors of the triple `x k • e + ε • Y k`. -/
lemma hasDerivAt_jacobi_line (e : Pt) (x : Fin 3 → ℝ) (Y : Fin 3 → Pt) :
    HasDerivAt (fun ε : ℝ => jacobiZ₁ (fun ε k => x k • e + ε • Y k) ε)
      ((b0 : ℂ) * (toC (Y 2) - toC (Y 0))) 0 ∧
    HasDerivAt (fun ε : ℝ => jacobiZ₂ (fun ε k => x k • e + ε • Y k) ε)
      ((a0 : ℂ) * toC (Y 1)) 0 := by
  refine ⟨?_, ?_⟩
  · show HasDerivAt
      (fun ε : ℝ => (b0 : ℂ) * (toC (x 2 • e + ε • Y 2) - toC (x 0 • e + ε • Y 0))) _ 0
    exact ((hasDerivAt_toC_line (x 2 • e) (Y 2)).sub
      (hasDerivAt_toC_line (x 0 • e) (Y 0))).const_mul _
  · show HasDerivAt (fun ε : ℝ => (a0 : ℂ) * toC (x 1 • e + ε • Y 1)) _ 0
    exact (hasDerivAt_toC_line (x 1 • e) (Y 1)).const_mul _

/-- At `ε = 0` the Jacobi vectors of the triple `x k • e + ε • Y k` are the real Jacobi
coordinates of `x`. -/
lemma jacobi_line_zero {e : Pt} (he : toC e = 1) (x : Fin 3 → ℝ) (Y : Fin 3 → Pt) :
    jacobiZ₁ (fun ε k => x k • e + ε • Y k) 0 = ((J₁ x : ℝ) : ℂ) ∧
    jacobiZ₂ (fun ε k => x k • e + ε • Y k) 0 = ((J₂ x : ℝ) : ℂ) := by
  refine ⟨?_, ?_⟩
  · show (b0 : ℂ) * (toC (x 2 • e + (0 : ℝ) • Y 2) - toC (x 0 • e + (0 : ℝ) • Y 0))
      = ((b0 * (x 2 - x 0) : ℝ) : ℂ)
    rw [zero_smul, zero_smul, add_zero, add_zero, map_smul, map_smul, he, Complex.real_smul,
      Complex.real_smul]
    push_cast
    ring
  · show (a0 : ℂ) * toC (x 1 • e + (0 : ℝ) • Y 1) = ((a0 * x 1 : ℝ) : ℂ)
    rw [zero_smul, add_zero, map_smul, he, Complex.real_smul]
    push_cast
    ring

/-- The imaginary parts of the Jacobi vectors of a triple of points are the Jacobi coordinates
of the components along the second axis. -/
lemma jacobi_im_eq {f : Pt} (hf : toC f = Complex.I) (Y : Fin 3 → Pt) :
    ((b0 : ℂ) * (toC (Y 2) - toC (Y 0))).im = J₁ (fun k => (inner ℝ f (Y k) : ℝ)) ∧
    ((a0 : ℂ) * toC (Y 1)).im = J₂ (fun k => (inner ℝ f (Y k) : ℝ)) := by
  refine ⟨?_, ?_⟩
  · show _ = b0 * ((inner ℝ f (Y 2) : ℝ) - (inner ℝ f (Y 0) : ℝ))
    rw [Complex.im_ofReal_mul, Complex.sub_im, inner_eq_toC_im hf, inner_eq_toC_im hf]
  · show _ = a0 * (inner ℝ f (Y 1) : ℝ)
    rw [Complex.im_ofReal_mul, inner_eq_toC_im hf]

/-- **The derivatives of the bending coordinates along a variation of a rectilinear state.**
Let `e` be the first coordinate axis and `f` the second. For three bodies at `x k • e` with
velocities `x' k • e`, and any displacements `Y k`, `Y' k` of positions and velocities, the
reduced coordinates `y, b, d` of the state with positions `x k • e + ε • Y k` and velocities
`x' k • e + ε • Y' k` are differentiable in `ε` at `0`. The derivatives are positive multiples
of the cross expressions of `beam_bending_ne_zero'` in the components of `Y, Y'` along `f`. -/
theorem hasDerivAt_bending_variation {e f : Pt} (he : toC e = 1) (hf : toC f = Complex.I)
    (x x' : Fin 3 → ℝ) (Y Y' : Fin 3 → Pt) (hX : J₁ x ≠ 0) :
    HasDerivAt (fun ε : ℝ => (toState
        (jacobiZ₁ (fun ε k => x k • e + ε • Y k) ε)
        (jacobiZ₂ (fun ε k => x k • e + ε • Y k) ε)
        (jacobiZ₁ (fun ε k => x' k • e + ε • Y' k) ε)
        (jacobiZ₂ (fun ε k => x' k • e + ε • Y' k) ε)).y)
      ((Complex.normSq (J₁ x : ℂ))⁻¹
        * (J₂ (fun k => (inner ℝ f (Y k) : ℝ)) * J₁ x
          - J₂ x * J₁ (fun k => (inner ℝ f (Y k) : ℝ)))) 0 ∧
    HasDerivAt (fun ε : ℝ => (toState
        (jacobiZ₁ (fun ε k => x k • e + ε • Y k) ε)
        (jacobiZ₂ (fun ε k => x k • e + ε • Y k) ε)
        (jacobiZ₁ (fun ε k => x' k • e + ε • Y' k) ε)
        (jacobiZ₂ (fun ε k => x' k • e + ε • Y' k) ε)).b)
      (bigR (J₁ x : ℂ) (J₂ x : ℂ) * (Complex.normSq (J₁ x : ℂ))⁻¹
        * (J₁ (fun k => (inner ℝ f (Y' k) : ℝ)) * J₁ x
          - J₁ x' * J₁ (fun k => (inner ℝ f (Y k) : ℝ)))) 0 ∧
    HasDerivAt (fun ε : ℝ => (toState
        (jacobiZ₁ (fun ε k => x k • e + ε • Y k) ε)
        (jacobiZ₂ (fun ε k => x k • e + ε • Y k) ε)
        (jacobiZ₁ (fun ε k => x' k • e + ε • Y' k) ε)
        (jacobiZ₂ (fun ε k => x' k • e + ε • Y' k) ε)).d)
      (bigR (J₁ x : ℂ) (J₂ x : ℂ) * (Complex.normSq (J₁ x : ℂ))⁻¹
        * (J₂ (fun k => (inner ℝ f (Y' k) : ℝ)) * J₁ x
          - J₂ x' * J₁ (fun k => (inner ℝ f (Y k) : ℝ)))) 0 := by
  obtain ⟨h1, h2⟩ := hasDerivAt_jacobi_line e x Y
  obtain ⟨h3, h4⟩ := hasDerivAt_jacobi_line e x' Y'
  obtain ⟨z1, z2⟩ := jacobi_line_zero he x Y
  obtain ⟨z3, z4⟩ := jacobi_line_zero he x' Y'
  obtain ⟨i1, i2⟩ := jacobi_im_eq hf Y
  obtain ⟨i3, i4⟩ := jacobi_im_eq hf Y'
  have hne : jacobiZ₁ (fun ε k => x k • e + ε • Y k) 0 ≠ 0 := by
    rw [z1]
    exact_mod_cast hX
  obtain ⟨k1, k2, k3⟩ := hasDerivAt_bending h1 h2 h3 h4
    (show (jacobiZ₁ (fun ε k => x k • e + ε • Y k) 0).im = 0 by
      rw [z1]; exact Complex.ofReal_im _)
    (show (jacobiZ₂ (fun ε k => x k • e + ε • Y k) 0).im = 0 by
      rw [z2]; exact Complex.ofReal_im _)
    (show (jacobiZ₁ (fun ε k => x' k • e + ε • Y' k) 0).im = 0 by
      rw [z3]; exact Complex.ofReal_im _)
    (show (jacobiZ₂ (fun ε k => x' k • e + ε • Y' k) 0).im = 0 by
      rw [z4]; exact Complex.ofReal_im _)
    hne
  simp only [z1, z2, z3, z4, i1, i2, i3, i4, Complex.ofReal_re] at k1 k2 k3
  exact ⟨k1, k2, k3⟩

/-- The derivative values of `hasDerivAt_bending_variation` for `y` and `d` vanish only if the
two cross expressions do. -/
lemma bending_values_ne_zero {X₁ X₂ c₁ c₃ : ℝ} (hX : X₁ ≠ 0) (h : ¬(c₁ = 0 ∧ c₃ = 0)) :
    ¬((Complex.normSq (X₁ : ℂ))⁻¹ * c₁ = 0 ∧
      bigR (X₁ : ℂ) (X₂ : ℂ) * (Complex.normSq (X₁ : ℂ))⁻¹ * c₃ = 0) := by
  have hZ : (X₁ : ℂ) ≠ 0 := by exact_mod_cast hX
  have hn : (Complex.normSq (X₁ : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero fun h0 => hZ (Complex.normSq_eq_zero.mp h0)
  have hR : bigR (X₁ : ℂ) (X₂ : ℂ) ≠ 0 := (bigR_pos (X₂ : ℂ) hZ).ne'
  rintro ⟨h1, h3⟩
  exact h ⟨(mul_eq_zero.mp h1).resolve_left hn,
    (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hR hn)⟩

/-- A pair `(y, d)` that is not zero has a nonzero image under the frame of the bending plane
at the Euler point, and so has `(y, -d)`. -/
theorem frame_ne_zero {y d : ℝ} (h : ¬(y = 0 ∧ d = 0)) :
    EulerBendingError.frame y d ≠ 0 ∧ EulerBendingError.frame y (-d) ≠ 0 := by
  have key : ∀ d' : ℝ, EulerBendingError.frame y d' = 0 → y = 0 ∧ d' = 0 := by
    intro d' h0
    have hre : (EulerBendingError.frame y d').re = 0 := by rw [h0]; rfl
    have him : (EulerBendingError.frame y d').im = 0 := by rw [h0]; rfl
    have hy : y = 0 := hre
    have hd' : (d' + EulerBendingError.shift * y) / RestMargins.omega = 0 := him
    rw [hy, mul_zero, add_zero] at hd'
    rcases div_eq_zero_iff.mp hd' with h1 | h1
    · exact ⟨hy, h1⟩
    · exact absurd h1 RestMargins.omega_pos.ne'
  refine ⟨fun h0 => h (key d h0), fun h0 => ?_⟩
  obtain ⟨h1, h2⟩ := key (-d) h0
  exact h ⟨h1, neg_eq_zero.mp h2⟩

/-! ## The reduced coordinates along the beam -/

/-- **A transverse variation of the beam moves the reduced state in the bending plane, at
every time.** Let `e` be the first coordinate axis and `f` the second. In the situation of
`beam_bending_ne_zero'` (a rectilinear motion `x` on the real axis for `t ≤ 0` with velocities
tending to a nonzero limit in the past, a Jacobi field `Y` with velocity tending to zero in the
past and with transverse part not identically zero), at every time `t ≤ 0` at which the first
variation of the angular momentum vanishes, the reduced coordinates `y` and `d` of the physical
state `(x t k • e + ε • Y t k, x' t k • e + ε • Y' t k)` are differentiable in `ε` at `0`, and
their derivatives are not both zero. -/
theorem reduced_bending_plane_ne_zero {G : ℝ} {m : Fin 3 → ℝ} {x x' : ℝ → Fin 3 → ℝ}
    {Y Y' : ℝ → Fin 3 → Pt} {e f : Pt} (he : toC e = 1) (hf : toC f = Complex.I)
    (hx : ∀ t ≤ 0, HasDerivAt x (x' t) t)
    (hx' : ∀ t ≤ 0, HasDerivAt x' (fun i => -pairLap G m (x t) (x t) i) t)
    (hd : ∀ t ≤ 0, ∀ i j, i ≠ j → x t i ≠ x t j)
    {a : Fin 3 → ℝ} (ha : a ≠ 0) (hxa : Tendsto x' atBot (𝓝 a))
    (hY : ∀ t ≤ 0, HasDerivAt Y (Y' t) t)
    (hY' : ∀ t ≤ 0, HasDerivAt Y' (accelD G m (fun k => x t k • e) (Y t)) t)
    (hYl : Tendsto Y' atBot (𝓝 0)) (hne : ∃ s ≤ 0, ∃ k, (inner ℝ f (Y s k) : ℝ) ≠ 0)
    (hcx : ∀ t ≤ 0, ∑ k, x t k = 0) (hcx' : ∀ t ≤ 0, ∑ k, x' t k = 0)
    (hcy : ∀ t ≤ 0, ∑ k, (inner ℝ f (Y t k) : ℝ) = 0)
    (hcy' : ∀ t ≤ 0, ∑ k, (inner ℝ f (Y' t k) : ℝ) = 0) :
    ∀ t ≤ 0,
      ∑ k, (x t k * (inner ℝ f (Y' t k) : ℝ) - x' t k * (inner ℝ f (Y t k) : ℝ)) = 0 →
      ∃ Dy Dd : ℝ,
        HasDerivAt (fun ε : ℝ => (toState
          (jacobiZ₁ (fun ε k => x t k • e + ε • Y t k) ε)
          (jacobiZ₂ (fun ε k => x t k • e + ε • Y t k) ε)
          (jacobiZ₁ (fun ε k => x' t k • e + ε • Y' t k) ε)
          (jacobiZ₂ (fun ε k => x' t k • e + ε • Y' t k) ε)).y) Dy 0 ∧
        HasDerivAt (fun ε : ℝ => (toState
          (jacobiZ₁ (fun ε k => x t k • e + ε • Y t k) ε)
          (jacobiZ₂ (fun ε k => x t k • e + ε • Y t k) ε)
          (jacobiZ₁ (fun ε k => x' t k • e + ε • Y' t k) ε)
          (jacobiZ₂ (fun ε k => x' t k • e + ε • Y' t k) ε)).d) Dd 0 ∧
        ¬(Dy = 0 ∧ Dd = 0) := by
  intro t ht hW
  have hX : J₁ (x t) ≠ 0 := by
    unfold J₁
    exact mul_ne_zero b0_pos.ne' (sub_ne_zero.mpr (hd t ht 2 0 (by decide)))
  obtain ⟨k1, -, k3⟩ := hasDerivAt_bending_variation he hf (x t) (x' t) (Y t) (Y' t) hX
  have hplane := beam_bending_plane_ne_zero' (G := G) (m := m) (x := x) (x' := x') (Y := Y)
    (Y' := Y') (norm_eq_one_of_toC he) (inner_eq_zero_of_toC he hf) hx hx' hd ha hxa hY hY' hYl
    hne hcx hcx' hcy hcy' t ht hW
  exact ⟨_, _, k1, k3, bending_values_ne_zero hX hplane⟩

/-- **The same in the frame of the bending plane at the Euler point.** The derivatives
`(Dy, Dd)` of `reduced_bending_plane_ne_zero` have a nonzero image under
`EulerBendingError.frame`, and so has `(Dy, -Dd)`. -/
theorem reduced_bending_frame_ne_zero {G : ℝ} {m : Fin 3 → ℝ} {x x' : ℝ → Fin 3 → ℝ}
    {Y Y' : ℝ → Fin 3 → Pt} {e f : Pt} (he : toC e = 1) (hf : toC f = Complex.I)
    (hx : ∀ t ≤ 0, HasDerivAt x (x' t) t)
    (hx' : ∀ t ≤ 0, HasDerivAt x' (fun i => -pairLap G m (x t) (x t) i) t)
    (hd : ∀ t ≤ 0, ∀ i j, i ≠ j → x t i ≠ x t j)
    {a : Fin 3 → ℝ} (ha : a ≠ 0) (hxa : Tendsto x' atBot (𝓝 a))
    (hY : ∀ t ≤ 0, HasDerivAt Y (Y' t) t)
    (hY' : ∀ t ≤ 0, HasDerivAt Y' (accelD G m (fun k => x t k • e) (Y t)) t)
    (hYl : Tendsto Y' atBot (𝓝 0)) (hne : ∃ s ≤ 0, ∃ k, (inner ℝ f (Y s k) : ℝ) ≠ 0)
    (hcx : ∀ t ≤ 0, ∑ k, x t k = 0) (hcx' : ∀ t ≤ 0, ∑ k, x' t k = 0)
    (hcy : ∀ t ≤ 0, ∑ k, (inner ℝ f (Y t k) : ℝ) = 0)
    (hcy' : ∀ t ≤ 0, ∑ k, (inner ℝ f (Y' t k) : ℝ) = 0) :
    ∀ t ≤ 0,
      ∑ k, (x t k * (inner ℝ f (Y' t k) : ℝ) - x' t k * (inner ℝ f (Y t k) : ℝ)) = 0 →
      ∃ Dy Dd : ℝ,
        HasDerivAt (fun ε : ℝ => (toState
          (jacobiZ₁ (fun ε k => x t k • e + ε • Y t k) ε)
          (jacobiZ₂ (fun ε k => x t k • e + ε • Y t k) ε)
          (jacobiZ₁ (fun ε k => x' t k • e + ε • Y' t k) ε)
          (jacobiZ₂ (fun ε k => x' t k • e + ε • Y' t k) ε)).y) Dy 0 ∧
        HasDerivAt (fun ε : ℝ => (toState
          (jacobiZ₁ (fun ε k => x t k • e + ε • Y t k) ε)
          (jacobiZ₂ (fun ε k => x t k • e + ε • Y t k) ε)
          (jacobiZ₁ (fun ε k => x' t k • e + ε • Y' t k) ε)
          (jacobiZ₂ (fun ε k => x' t k • e + ε • Y' t k) ε)).d) Dd 0 ∧
        EulerBendingError.frame Dy Dd ≠ 0 ∧ EulerBendingError.frame Dy (-Dd) ≠ 0 := by
  intro t ht hW
  obtain ⟨Dy, Dd, k1, k3, hD⟩ := reduced_bending_plane_ne_zero (G := G) (m := m) (x := x)
    (x' := x') (Y := Y) (Y' := Y') he hf hx hx' hd ha hxa hY hY' hYl hne hcx hcx' hcy hcy' t ht hW
  exact ⟨Dy, Dd, k1, k3, (frame_ne_zero hD).1, (frame_ne_zero hD).2⟩

/-- **Unit masses, with the angular momentum condition at one time.** For three unit masses it
suffices that the first variation of the angular momentum vanishes at one time `s₀ ≤ 0`: then
at every time `t ≤ 0` the derivatives at `ε = 0` of the reduced coordinates `y` and `d` of the
physical state `(x t k • e + ε • Y t k, x' t k • e + ε • Y' t k)` exist and are not both zero,
and their images under the frame of the bending plane are nonzero. -/
theorem reduced_bending_plane_ne_zero_unit {G : ℝ} {x x' : ℝ → Fin 3 → ℝ}
    {Y Y' : ℝ → Fin 3 → Pt} {e f : Pt} (he : toC e = 1) (hf : toC f = Complex.I)
    (hx : ∀ t ≤ 0, HasDerivAt x (x' t) t)
    (hx' : ∀ t ≤ 0, HasDerivAt x' (fun i => -pairLap G (fun _ => 1) (x t) (x t) i) t)
    (hd : ∀ t ≤ 0, ∀ i j, i ≠ j → x t i ≠ x t j)
    {a : Fin 3 → ℝ} (ha : a ≠ 0) (hxa : Tendsto x' atBot (𝓝 a))
    (hY : ∀ t ≤ 0, HasDerivAt Y (Y' t) t)
    (hY' : ∀ t ≤ 0, HasDerivAt Y' (accelD G (fun _ => 1) (fun k => x t k • e) (Y t)) t)
    (hYl : Tendsto Y' atBot (𝓝 0)) (hne : ∃ s ≤ 0, ∃ k, (inner ℝ f (Y s k) : ℝ) ≠ 0)
    (hcx : ∀ t ≤ 0, ∑ k, x t k = 0) (hcx' : ∀ t ≤ 0, ∑ k, x' t k = 0)
    (hcy : ∀ t ≤ 0, ∑ k, (inner ℝ f (Y t k) : ℝ) = 0)
    (hcy' : ∀ t ≤ 0, ∑ k, (inner ℝ f (Y' t k) : ℝ) = 0)
    {s₀ : ℝ} (hs₀ : s₀ ≤ 0)
    (hW : ∑ k, (x s₀ k * (inner ℝ f (Y' s₀ k) : ℝ) - x' s₀ k * (inner ℝ f (Y s₀ k) : ℝ)) = 0) :
    ∀ t ≤ 0,
      ∃ Dy Dd : ℝ,
        HasDerivAt (fun ε : ℝ => (toState
          (jacobiZ₁ (fun ε k => x t k • e + ε • Y t k) ε)
          (jacobiZ₂ (fun ε k => x t k • e + ε • Y t k) ε)
          (jacobiZ₁ (fun ε k => x' t k • e + ε • Y' t k) ε)
          (jacobiZ₂ (fun ε k => x' t k • e + ε • Y' t k) ε)).y) Dy 0 ∧
        HasDerivAt (fun ε : ℝ => (toState
          (jacobiZ₁ (fun ε k => x t k • e + ε • Y t k) ε)
          (jacobiZ₂ (fun ε k => x t k • e + ε • Y t k) ε)
          (jacobiZ₁ (fun ε k => x' t k • e + ε • Y' t k) ε)
          (jacobiZ₂ (fun ε k => x' t k • e + ε • Y' t k) ε)).d) Dd 0 ∧
        ¬(Dy = 0 ∧ Dd = 0) ∧
        EulerBendingError.frame Dy Dd ≠ 0 ∧ EulerBendingError.frame Dy (-Dd) ≠ 0 := by
  intro t ht
  have hWt : ∑ k, (x t k * (inner ℝ f (Y' t k) : ℝ) - x' t k * (inner ℝ f (Y t k) : ℝ)) = 0 := by
    rw [transverse_wronskian_const_unit (G := G) (x := x) (x' := x') (Y := Y) (Y' := Y')
      (f := f) (norm_eq_one_of_toC he) (inner_eq_zero_of_toC he hf) hx hx' hY hY' s₀ hs₀ t ht]
    exact hW
  obtain ⟨Dy, Dd, k1, k3, hD⟩ := reduced_bending_plane_ne_zero (G := G) (m := fun _ => 1)
    (x := x) (x' := x') (Y := Y) (Y' := Y') he hf hx hx' hd ha hxa hY hY' hYl hne hcx hcx' hcy
    hcy' t ht hWt
  exact ⟨Dy, Dd, k1, k3, hD, (frame_ne_zero hD).1, (frame_ne_zero hD).2⟩

end CollinearScattering
