import CollinearScattering.EulerEjection

/-!
# Planar central configurations of three equal masses

Three unit masses, `G = 1`. A configuration with centre of mass `0` and pairwise distinct
positions is central (`IsCentral`) if `accel 1 (fun _ => 1) q i = -λ • q i` for one `λ`.

* `central_classification`: a central configuration of unit size is a rotation of `lagrange0` or
  of its mirror image `lagrangeMirror`, or an Euler configuration (one body at the origin, the
  other two opposite at distance `1/√2`).
* `lagrange0_isCentral`, `euler0_isCentral`: the converse checks.

Route, in the coordinates of the bodies: with `a_ij = 1/r_ij³ - λ/3` and centre of mass `0` the
equation of body `0` reads `a01 (q1 - q0) + a02 (q2 - q0) = 0`. If the bodies are not collinear
this forces `a01 = a02 = a12 = 0`, so all distances are equal (`noncollinear_case`). If they are
collinear, `q2 - q0 = s (q1 - q0)` and two scalar equations in `s` reduce to
`(s - 2) (s - 1/2) (s + 1) = 0` up to positive factors (`collinear_core`).
-/

namespace CollinearScattering.CentralConfigs

open EulerEjection

noncomputable section

lemma normsq (p : Pt) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [sq_abs]

lemma rot_apply_zero (θ : ℝ) (z : Pt) : rot θ z 0 = Real.cos θ * z 0 - Real.sin θ * z 1 := by
  simp [rot, perp]; ring

lemma rot_apply_one (θ : ℝ) (z : Pt) : rot θ z 1 = Real.sin θ * z 0 + Real.cos θ * z 1 := by
  simp [rot, perp]; ring

lemma accel_zero (q : Fin 3 → Pt) : accel 1 (fun _ => 1) q 0 =
    (1 / ‖q 1 - q 0‖ ^ 3) • (q 1 - q 0) + (1 / ‖q 2 - q 0‖ ^ 3) • (q 2 - q 0) := by
  simp [accel, Fin.sum_univ_three]

lemma accel_one (q : Fin 3 → Pt) : accel 1 (fun _ => 1) q 1 =
    (1 / ‖q 0 - q 1‖ ^ 3) • (q 0 - q 1) + (1 / ‖q 2 - q 1‖ ^ 3) • (q 2 - q 1) := by
  simp [accel, Fin.sum_univ_three]

lemma pt_ext {p p' : Pt} (h0 : p 0 = p' 0) (h1 : p 1 = p' 1) : p = p' := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-! ## The real algebra of the collinear case -/

lemma core_poly {s b c m β γ : ℝ} (f1 : 1 - m + s * (b - m) = 0)
    (f2 : -(1 - m) + (s - 1) * (c - m) = 0) (hb : b * s ^ 3 = β) (hc : c * (s - 1) ^ 3 = γ) :
    (1 + s) * s ^ 2 * (s - 1) ^ 2 - (1 + s) * s ^ 2 * γ - (2 - s) * s ^ 2 * (s - 1) ^ 2
      - (2 - s) * (s - 1) ^ 2 * β = 0 := by
  linear_combination s ^ 2 * (s - 1) ^ 2 * (-(1 + s) * f2 - (2 - s) * f1)
    + (1 + s) * s ^ 2 * hc + (2 - s) * (s - 1) ^ 2 * hb

/-- The collinear central configurations of three equal masses: with the second body at
`s` times the first relative position, the equations force `s ∈ {2, 1/2, -1}`. -/
lemma collinear_core {s A B C l ρ : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hA : A * ρ ^ 3 = 1) (hB : B * (|s| * ρ) ^ 3 = 1) (hC : C * (|s - 1| * ρ) ^ 3 = 1)
    (e1 : (A - l / 3) + s * (B - l / 3) = 0) (e2 : -(A - l / 3) + (s - 1) * (C - l / 3) = 0) :
    s = 2 ∨ s = 1 / 2 ∨ s = -1 := by
  have f1 : 1 - l * ρ ^ 3 / 3 + s * (B * ρ ^ 3 - l * ρ ^ 3 / 3) = 0 := by
    linear_combination ρ ^ 3 * e1 - hA
  have f2 : -(1 - l * ρ ^ 3 / 3) + (s - 1) * (C * ρ ^ 3 - l * ρ ^ 3 / 3) = 0 := by
    linear_combination ρ ^ 3 * e2 + hA
  rcases lt_trichotomy s 0 with hs | hs | hs
  · -- `s < 0`: body 0 in the middle
    rw [abs_of_neg hs] at hB
    rw [abs_of_neg (by linarith : s - 1 < 0)] at hC
    have hb : B * ρ ^ 3 * s ^ 3 = -1 := by linear_combination -hB
    have hc : C * ρ ^ 3 * (s - 1) ^ 3 = -1 := by linear_combination -hC
    have h := core_poly f1 f2 hb hc
    have h' : (s + 1) * (2 * s ^ 4 - 7 * s ^ 3 + 11 * s ^ 2 - 7 * s + 2) = 0 := by
      linear_combination h
    have hQ : 0 < 2 * s ^ 4 - 7 * s ^ 3 + 11 * s ^ 2 - 7 * s + 2 := by
      have e : 2 * s ^ 4 - 7 * s ^ 3 + 11 * s ^ 2 - 7 * s + 2
          = 2 * s ^ 4 + 11 * s ^ 2 + 2 + (-s) * (7 * s ^ 2 + 7) := by ring
      have : 0 < (-s) * (7 * s ^ 2 + 7) := mul_pos (by linarith) (by positivity)
      rw [e]; positivity
    rcases mul_eq_zero.mp h' with h1 | h1
    · right; right; linarith
    · exact absurd h1 hQ.ne'
  · exact absurd hs hs0
  · rw [abs_of_pos hs] at hB
    have hb : B * ρ ^ 3 * s ^ 3 = 1 := by linear_combination hB
    rcases lt_or_gt_of_ne hs1 with hs' | hs'
    · -- `0 < s < 1`: body 2 in the middle
      rw [abs_of_neg (by linarith : s - 1 < 0)] at hC
      have hc : C * ρ ^ 3 * (s - 1) ^ 3 = -1 := by linear_combination -hC
      have h := core_poly f1 f2 hb hc
      have h' : (2 * s - 1) * (s ^ 4 - 2 * s ^ 3 + 2 * s ^ 2 - s + 2) = 0 := by
        linear_combination h
      have hQ : 0 < s ^ 4 - 2 * s ^ 3 + 2 * s ^ 2 - s + 2 := by
        have e : s ^ 4 - 2 * s ^ 3 + 2 * s ^ 2 - s + 2
            = (s * (s - 1)) ^ 2 + (s - 1 / 2) ^ 2 + 7 / 4 := by ring
        rw [e]; positivity
      rcases mul_eq_zero.mp h' with h1 | h1
      · right; left; linarith
      · exact absurd h1 hQ.ne'
    · -- `s > 1`: body 1 in the middle
      rw [abs_of_pos (by linarith : 0 < s - 1)] at hC
      have hc : C * ρ ^ 3 * (s - 1) ^ 3 = 1 := by linear_combination hC
      have h := core_poly f1 f2 hb hc
      have h' : (s - 2) * (2 * s ^ 4 - s ^ 3 + 2 * s ^ 2 - 2 * s + 1) = 0 := by
        linear_combination h
      have hQ : 0 < 2 * s ^ 4 - s ^ 3 + 2 * s ^ 2 - 2 * s + 1 := by
        have e : 2 * s ^ 4 - s ^ 3 + 2 * s ^ 2 - 2 * s + 1
            = s ^ 3 * (2 * s - 1) + (2 * s) * (s - 1) + 1 := by ring
        have h1 : 0 < s ^ 3 * (2 * s - 1) := mul_pos (by positivity) (by linarith)
        have h2 : 0 < (2 * s) * (s - 1) := mul_pos (by linarith) (by linarith)
        rw [e]; linarith
      rcases mul_eq_zero.mp h' with h1 | h1
      · left; linarith
      · exact absurd h1 hQ.ne'

/-! ## The central configuration equations in coordinates -/

/-- The hypotheses shared by both cases, in the coordinates `(x i, y i)` of the bodies, with
`A, B, C` the inverse cubes of the distances `r01, r02, r12`. -/
structure CoordHyp (x0 y0 x1 y1 x2 y2 l A B C r01 r02 r12 : ℝ) : Prop where
  hcx : x0 + x1 + x2 = 0
  hcy : y0 + y1 + y2 = 0
  hS : x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2 + x2 ^ 2 + y2 ^ 2 = 1
  hr01 : 0 < r01
  hr02 : 0 < r02
  hr12 : 0 < r12
  d01 : r01 ^ 2 = (x1 - x0) ^ 2 + (y1 - y0) ^ 2
  d02 : r02 ^ 2 = (x2 - x0) ^ 2 + (y2 - y0) ^ 2
  d12 : r12 ^ 2 = (x2 - x1) ^ 2 + (y2 - y1) ^ 2
  hA : A * r01 ^ 3 = 1
  hB : B * r02 ^ 3 = 1
  hC : C * r12 ^ 3 = 1
  E0x : A * (x1 - x0) + B * (x2 - x0) = -l * x0
  E0y : A * (y1 - y0) + B * (y2 - y0) = -l * y0
  E1x : A * (x0 - x1) + C * (x2 - x1) = -l * x1
  E1y : A * (y0 - y1) + C * (y2 - y1) = -l * y1

lemma abs_mul_eq_of_sq {r ρ t : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (h : r ^ 2 = t ^ 2 * ρ ^ 2) :
    r = |t| * ρ := by
  rw [← pow_left_inj₀ hr (by positivity) two_ne_zero, mul_pow, sq_abs]
  exact h

/-- **Collinear case.** If the three bodies are collinear (`D = 0`) the middle body is at the
origin and the outer two are opposite, at distance `1/√2` from it. -/
lemma collinear_case {x0 y0 x1 y1 x2 y2 l A B C r01 r02 r12 : ℝ}
    (H : CoordHyp x0 y0 x1 y1 x2 y2 l A B C r01 r02 r12)
    (h20 : ¬ (x2 = x0 ∧ y2 = y0)) (h21 : ¬ (x2 = x1 ∧ y2 = y1))
    (hD : (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0) = 0) :
    (x1 = 0 ∧ y1 = 0 ∧ x2 = -x0 ∧ y2 = -y0 ∧ x0 ^ 2 + y0 ^ 2 = 1 / 2) ∨
    (x2 = 0 ∧ y2 = 0 ∧ x1 = -x0 ∧ y1 = -y0 ∧ x0 ^ 2 + y0 ^ 2 = 1 / 2) ∨
    (x0 = 0 ∧ y0 = 0 ∧ x2 = -x1 ∧ y2 = -y1 ∧ x1 ^ 2 + y1 ^ 2 = 1 / 2) := by
  obtain ⟨hcx, hcy, hS, hr01, hr02, hr12, d01, d02, d12, hA, hB, hC, E0x, E0y, E1x, E1y⟩ := H
  have hρ2 : r01 ^ 2 ≠ 0 := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = ((x1 - x0) * (x2 - x0) + (y1 - y0) * (y2 - y0)) / r01 ^ 2 :=
    ⟨_, rfl⟩
  have hsr : s * r01 ^ 2 = (x1 - x0) * (x2 - x0) + (y1 - y0) * (y2 - y0) := by
    rw [hs]; field_simp
  have kx : (x2 - x0) * r01 ^ 2 = (s * r01 ^ 2) * (x1 - x0) := by
    rw [hsr]; linear_combination (x2 - x0) * d01 - (y1 - y0) * hD
  have ky : (y2 - y0) * r01 ^ 2 = (s * r01 ^ 2) * (y1 - y0) := by
    rw [hsr]; linear_combination (y2 - y0) * d01 + (x1 - x0) * hD
  have hsx : x2 - x0 = s * (x1 - x0) := by
    apply mul_right_cancel₀ hρ2; linear_combination kx
  have hsy : y2 - y0 = s * (y1 - y0) := by
    apply mul_right_cancel₀ hρ2; linear_combination ky
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h20 ⟨by linarith, by linarith⟩
  have hs1 : s ≠ 1 := by
    rintro rfl
    exact h21 ⟨by linarith, by linarith⟩
  have hr02' : r02 = |s| * r01 := abs_mul_eq_of_sq hr02.le hr01.le (by
    rw [d02, d01, hsx, hsy]; ring)
  have hr12' : r12 = |s - 1| * r01 := abs_mul_eq_of_sq hr12.le hr01.le (by
    rw [d12, d01, show x2 - x1 = (s - 1) * (x1 - x0) by linear_combination hsx,
      show y2 - y1 = (s - 1) * (y1 - y0) by linear_combination hsy]; ring)
  -- the two scalar equations
  have g1x : ((A - l / 3) + s * (B - l / 3)) * (x1 - x0) = 0 := by
    linear_combination E0x - (l / 3) * hcx - (B - l / 3) * hsx
  have g1y : ((A - l / 3) + s * (B - l / 3)) * (y1 - y0) = 0 := by
    linear_combination E0y - (l / 3) * hcy - (B - l / 3) * hsy
  have g2x : (-(A - l / 3) + (s - 1) * (C - l / 3)) * (x1 - x0) = 0 := by
    linear_combination E1x - (l / 3) * hcx - (C - l / 3) * hsx
  have g2y : (-(A - l / 3) + (s - 1) * (C - l / 3)) * (y1 - y0) = 0 := by
    linear_combination E1y - (l / 3) * hcy - (C - l / 3) * hsy
  have e1 : (A - l / 3) + s * (B - l / 3) = 0 := by
    have : ((A - l / 3) + s * (B - l / 3)) * r01 ^ 2 = 0 := by
      linear_combination (x1 - x0) * g1x + (y1 - y0) * g1y
        + ((A - l / 3) + s * (B - l / 3)) * d01
    exact (mul_eq_zero.mp this).resolve_right hρ2
  have e2 : -(A - l / 3) + (s - 1) * (C - l / 3) = 0 := by
    have : (-(A - l / 3) + (s - 1) * (C - l / 3)) * r01 ^ 2 = 0 := by
      linear_combination (x1 - x0) * g2x + (y1 - y0) * g2y
        + (-(A - l / 3) + (s - 1) * (C - l / 3)) * d01
    exact (mul_eq_zero.mp this).resolve_right hρ2
  rw [hr02'] at hB
  rw [hr12'] at hC
  rcases collinear_core hs0 hs1 hA hB hC e1 e2 with h | h | h
  · subst h
    have ex : x1 = 0 := by linear_combination (hcx - hsx) / 3
    have ey : y1 = 0 := by linear_combination (hcy - hsy) / 3
    have hx2 : x2 = -x0 := by linear_combination hsx + 2 * ex
    have hy2 : y2 = -y0 := by linear_combination hsy + 2 * ey
    left
    refine ⟨ex, ey, hx2, hy2, ?_⟩
    linear_combination hS / 2 - (x1 / 2) * ex - (y1 / 2) * ey - ((x2 - x0) / 2) * hx2
      - ((y2 - y0) / 2) * hy2
  · subst h
    have hx1 : x1 = -x0 := by linear_combination (2 / 3) * (hcx - hsx)
    have hy1 : y1 = -y0 := by linear_combination (2 / 3) * (hcy - hsy)
    have ex : x2 = 0 := by linear_combination hsx + hx1 / 2
    have ey : y2 = 0 := by linear_combination hsy + hy1 / 2
    right; left
    refine ⟨ex, ey, hx1, hy1, ?_⟩
    linear_combination hS / 2 - ((x1 - x0) / 2) * hx1 - ((y1 - y0) / 2) * hy1 - (x2 / 2) * ex
      - (y2 / 2) * ey
  · subst h
    have ex : x0 = 0 := by linear_combination (hcx - hsx) / 3
    have ey : y0 = 0 := by linear_combination (hcy - hsy) / 3
    have hx2 : x2 = -x1 := by linear_combination hsx + 2 * ex
    have hy2 : y2 = -y1 := by linear_combination hsy + 2 * ey
    right; right
    refine ⟨ex, ey, hx2, hy2, ?_⟩
    linear_combination hS / 2 - (x0 / 2) * ex - (y0 / 2) * ey - ((x2 - x1) / 2) * hx2
      - ((y2 - y1) / 2) * hy2

/-- **Non-collinear case.** If the three bodies are not collinear the three mutual distances
are equal (to `1`), and the first two bodies satisfy `|z₀|² = 1/3`, `z₀ · z₁ = -1/6`,
`det (z₀, z₁) = D/3`, `det (z₀, z₁)² = 1/12`. -/
lemma noncollinear_case {x0 y0 x1 y1 x2 y2 l A B C r01 r02 r12 : ℝ}
    (H : CoordHyp x0 y0 x1 y1 x2 y2 l A B C r01 r02 r12)
    (hD : (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0) ≠ 0) :
    x0 ^ 2 + y0 ^ 2 = 1 / 3 ∧ x0 * x1 + y0 * y1 = -1 / 6 ∧
    3 * (x0 * y1 - y0 * x1) = (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0) ∧
    (x0 * y1 - y0 * x1) ^ 2 = 1 / 12 := by
  obtain ⟨hcx, hcy, hS, hr01, hr02, hr12, d01, d02, d12, hA, hB, hC, E0x, E0y, E1x, E1y⟩ := H
  have F0x : (A - l / 3) * (x1 - x0) + (B - l / 3) * (x2 - x0) = 0 := by
    linear_combination E0x - (l / 3) * hcx
  have F0y : (A - l / 3) * (y1 - y0) + (B - l / 3) * (y2 - y0) = 0 := by
    linear_combination E0y - (l / 3) * hcy
  have F1x : (A - l / 3) * (x0 - x1) + (C - l / 3) * (x2 - x1) = 0 := by
    linear_combination E1x - (l / 3) * hcx
  have F1y : (A - l / 3) * (y0 - y1) + (C - l / 3) * (y2 - y1) = 0 := by
    linear_combination E1y - (l / 3) * hcy
  have hA0 : (A - l / 3) * ((x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0)) = 0 := by
    linear_combination (y2 - y0) * F0x - (x2 - x0) * F0y
  have hB0 : (B - l / 3) * ((x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0)) = 0 := by
    linear_combination (x1 - x0) * F0y - (y1 - y0) * F0x
  have hC0 : (C - l / 3) * ((x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0)) = 0 := by
    linear_combination (y0 - y1) * F1x - (x0 - x1) * F1y
  have eA := sub_eq_zero.mp ((mul_eq_zero.mp hA0).resolve_right hD)
  have eB := sub_eq_zero.mp ((mul_eq_zero.mp hB0).resolve_right hD)
  have eC := sub_eq_zero.mp ((mul_eq_zero.mp hC0).resolve_right hD)
  have hAne : A ≠ 0 := by
    rintro h; rw [h, zero_mul] at hA; exact zero_ne_one hA
  have c02 : r01 ^ 3 = r02 ^ 3 := by
    apply mul_left_cancel₀ hAne
    linear_combination hA - hB - r02 ^ 3 * (eA - eB)
  have c12 : r01 ^ 3 = r12 ^ 3 := by
    apply mul_left_cancel₀ hAne
    linear_combination hA - hC - r12 ^ 3 * (eA - eC)
  have e02 : r01 = r02 := (pow_left_inj₀ hr01.le hr02.le (by norm_num)).mp c02
  have e12 : r01 = r12 := (pow_left_inj₀ hr01.le hr12.le (by norm_num)).mp c12
  rw [← e02] at d02
  rw [← e12] at d12
  have hR : r01 ^ 2 = 1 := by
    linear_combination (d01 + d02 + d12) / 3 + hS - ((x0 + x1 + x2) / 3) * hcx
      - ((y0 + y1 + y2) / 3) * hcy
  have n0 : x0 ^ 2 + y0 ^ 2 = 1 / 3 := by
    linear_combination -(d01 + d02) / 3 + (2 / 3) * hR - hS / 3 + (2 / 3) * x0 * hcx
      + (2 / 3) * y0 * hcy
  have n1 : x1 ^ 2 + y1 ^ 2 = 1 / 3 := by
    linear_combination -(d01 + d12) / 3 + (2 / 3) * hR - hS / 3 + (2 / 3) * x1 * hcx
      + (2 / 3) * y1 * hcy
  have dot : x0 * x1 + y0 * y1 = -1 / 6 := by
    linear_combination n0 / 2 + n1 / 2 - hR / 2 + d01 / 2
  refine ⟨n0, dot, ?_, ?_⟩
  · linear_combination -(x1 - x0) * hcy + (y1 - y0) * hcx
  · linear_combination (x1 ^ 2 + y1 ^ 2) * n0 + (1 / 3) * n1 - (x0 * x1 + y0 * y1 - 1 / 6) * dot

/-! ## Definitions and the classification -/

/-- Mirror image in the first coordinate axis. -/
def mirror (p : Pt) : Pt := !₂[p 0, -p 1]

/-- The mirror image of `lagrange0` in the first coordinate axis. -/
def lagrangeMirror : Fin 3 → Pt := fun i => mirror (lagrange0 i)

/-- A central configuration of three unit masses (`G = 1`): centre of mass at the origin,
pairwise distinct positions, and accelerations `-λ q i` for one `λ`. -/
structure IsCentral (q : Fin 3 → Pt) : Prop where
  com : ∑ i, q i = 0
  distinct : ∀ i j, i ≠ j → q i ≠ q j
  central : ∃ l : ℝ, ∀ i, accel 1 (fun _ => 1) q i = -l • q i

lemma lag00 : lagrange0 0 0 = -(1 / 2) := rfl
lemma lag01 : lagrange0 0 1 = (1 / √3) / 2 := by
  rw [show lagrange0 0 1 = 1 / (2 * √3) from rfl]; ring
lemma lag10 : lagrange0 1 0 = 0 := rfl
lemma lag11 : lagrange0 1 1 = -(1 / √3) := rfl
lemma lag20 : lagrange0 2 0 = 1 / 2 := rfl
lemma lag21 : lagrange0 2 1 = (1 / √3) / 2 := by
  rw [show lagrange0 2 1 = 1 / (2 * √3) from rfl]; ring

lemma lagM0 (i : Fin 3) : lagrangeMirror i 0 = lagrange0 i 0 := rfl
lemma lagM1 (i : Fin 3) : lagrangeMirror i 1 = -lagrange0 i 1 := rfl

lemma norm_eq_inv_sqrt_two {p : Pt} (h : p 0 ^ 2 + p 1 ^ 2 = 1 / 2) : ‖p‖ = 1 / √2 := by
  rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, normsq, h, div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- **Classification of the planar central configurations of three equal masses.** A central
configuration of unit size is either a rotation of the Lagrange configuration `lagrange0` or of
its mirror image, or an Euler configuration: one body `k` at the origin and the other two
opposite, at distance `1/√2` from it. -/
theorem central_classification {q : Fin 3 → Pt} (hq : IsCentral q) (hsz : configSize q = 1) :
    (∃ ψ, (q = fun i => rot ψ (lagrange0 i)) ∨ (q = fun i => rot ψ (lagrangeMirror i))) ∨
    (∃ k i j : Fin 3, i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ q k = 0 ∧ q j = -q i ∧ ‖q i‖ = 1 / √2) := by
  obtain ⟨hcom, hd, l, hl⟩ := hq
  rw [Fin.sum_univ_three] at hcom
  have hcx : q 0 0 + q 1 0 + q 2 0 = 0 := by
    have h := congrArg (fun p : Pt => p 0) hcom
    simpa using h
  have hcy : q 0 1 + q 1 1 + q 2 1 = 0 := by
    have h := congrArg (fun p : Pt => p 1) hcom
    simpa using h
  have hS : q 0 0 ^ 2 + q 0 1 ^ 2 + q 1 0 ^ 2 + q 1 1 ^ 2 + q 2 0 ^ 2 + q 2 1 ^ 2 = 1 := by
    have h : ∑ i, ‖q i‖ ^ 2 = 1 := by
      unfold configSize at hsz
      rwa [Real.sqrt_eq_one] at hsz
    rw [Fin.sum_univ_three, normsq, normsq, normsq] at h
    linear_combination h
  have hne : ∀ i j, i ≠ j → 0 < ‖q j - q i‖ := fun i j h =>
    norm_pos_iff.mpr (sub_ne_zero.mpr (hd j i (Ne.symm h)))
  have dsq : ∀ i j, ‖q j - q i‖ ^ 2 = (q j 0 - q i 0) ^ 2 + (q j 1 - q i 1) ^ 2 := by
    intro i j; rw [normsq]; simp
  have E0 := hl 0
  rw [accel_zero] at E0
  have E1 := hl 1
  rw [accel_one, norm_sub_rev (q 0) (q 1)] at E1
  have E0x : (1 / ‖q 1 - q 0‖ ^ 3) * (q 1 0 - q 0 0) + (1 / ‖q 2 - q 0‖ ^ 3) * (q 2 0 - q 0 0)
      = -l * q 0 0 := by
    have h := congrArg (fun p : Pt => p 0) E0
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul,
      neg_smul] at h
    linear_combination h
  have E0y : (1 / ‖q 1 - q 0‖ ^ 3) * (q 1 1 - q 0 1) + (1 / ‖q 2 - q 0‖ ^ 3) * (q 2 1 - q 0 1)
      = -l * q 0 1 := by
    have h := congrArg (fun p : Pt => p 1) E0
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul,
      neg_smul] at h
    linear_combination h
  have E1x : (1 / ‖q 1 - q 0‖ ^ 3) * (q 0 0 - q 1 0) + (1 / ‖q 2 - q 1‖ ^ 3) * (q 2 0 - q 1 0)
      = -l * q 1 0 := by
    have h := congrArg (fun p : Pt => p 0) E1
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul,
      neg_smul] at h
    linear_combination h
  have E1y : (1 / ‖q 1 - q 0‖ ^ 3) * (q 0 1 - q 1 1) + (1 / ‖q 2 - q 1‖ ^ 3) * (q 2 1 - q 1 1)
      = -l * q 1 1 := by
    have h := congrArg (fun p : Pt => p 1) E1
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul,
      neg_smul] at h
    linear_combination h
  have H : CoordHyp (q 0 0) (q 0 1) (q 1 0) (q 1 1) (q 2 0) (q 2 1) l
      (1 / ‖q 1 - q 0‖ ^ 3) (1 / ‖q 2 - q 0‖ ^ 3) (1 / ‖q 2 - q 1‖ ^ 3)
      ‖q 1 - q 0‖ ‖q 2 - q 0‖ ‖q 2 - q 1‖ :=
    ⟨hcx, hcy, hS, hne 0 1 (by decide), hne 0 2 (by decide), hne 1 2 (by decide),
      dsq 0 1, dsq 0 2, dsq 1 2,
      one_div_mul_cancel (pow_ne_zero 3 (hne 0 1 (by decide)).ne'),
      one_div_mul_cancel (pow_ne_zero 3 (hne 0 2 (by decide)).ne'),
      one_div_mul_cancel (pow_ne_zero 3 (hne 1 2 (by decide)).ne'),
      E0x, E0y, E1x, E1y⟩
  by_cases hD : (q 1 0 - q 0 0) * (q 2 1 - q 0 1) - (q 1 1 - q 0 1) * (q 2 0 - q 0 0) = 0
  · right
    have h20 : ¬ (q 2 0 = q 0 0 ∧ q 2 1 = q 0 1) := fun h =>
      hd 2 0 (by decide) (pt_ext h.1 h.2)
    have h21 : ¬ (q 2 0 = q 1 0 ∧ q 2 1 = q 1 1) := fun h =>
      hd 2 1 (by decide) (pt_ext h.1 h.2)
    rcases collinear_case H h20 h21 hD with
      ⟨e1, e2, e3, e4, e5⟩ | ⟨e1, e2, e3, e4, e5⟩ | ⟨e1, e2, e3, e4, e5⟩
    · exact ⟨1, 0, 2, by decide, by decide, by decide, pt_ext (by simp [e1]) (by simp [e2]),
        pt_ext (by simp [e3]) (by simp [e4]), norm_eq_inv_sqrt_two e5⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, pt_ext (by simp [e1]) (by simp [e2]),
        pt_ext (by simp [e3]) (by simp [e4]), norm_eq_inv_sqrt_two e5⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, pt_ext (by simp [e1]) (by simp [e2]),
        pt_ext (by simp [e3]) (by simp [e4]), norm_eq_inv_sqrt_two e5⟩
  · left
    obtain ⟨n0, dot, det3, det2⟩ := noncollinear_case H hD
    obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = 1 / √3 := ⟨_, rfl⟩
    have hkpos : 0 < k := by rw [hkdef]; positivity
    have hk : 3 * k ^ 2 = 1 := by
      rw [hkdef, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have L01 : lagrange0 0 1 = k / 2 := by rw [lag01, hkdef]
    have L11 : lagrange0 1 1 = -k := by rw [lag11, hkdef]
    have L21 : lagrange0 2 1 = k / 2 := by rw [lag21, hkdef]
    rcases lt_or_gt_of_ne hD with hneg | hpos
    · -- negative orientation: the mirror image of `lagrange0`
      have hdet : q 0 0 * q 1 1 - q 0 1 * q 1 0 = -(k / 2) := by
        have h1 : 0 < -(q 0 0 * q 1 1 - q 0 1 * q 1 0) := by linarith
        have h2 : -(q 0 0 * q 1 1 - q 0 1 * q 1 0) = k / 2 :=
          (pow_left_inj₀ h1.le (by positivity) two_ne_zero).mp (by linear_combination det2 - hk / 12)
        linarith
      have hnorm : ‖lagrangeMirror 0‖ = ‖q 0‖ := by
        rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, normsq, normsq, lagM0,
          lagM1, lag00, L01, n0]
        linear_combination hk / 12
      obtain ⟨θ, hθ⟩ := exists_rot hnorm
      have h0x : q 0 0 = Real.cos θ * (-(1 / 2)) - Real.sin θ * (-(k / 2)) := by
        rw [← hθ, rot_apply_zero, lagM0, lagM1, lag00, L01]
      have h0y : q 0 1 = Real.sin θ * (-(1 / 2)) + Real.cos θ * (-(k / 2)) := by
        rw [← hθ, rot_apply_one, lagM0, lagM1, lag00, L01]
      have e : (1 / 3) * q 1 0 = (-1 / 6) * q 0 0 + (k / 2) * q 0 1 := by
        linear_combination -(q 1 0) * n0 + q 0 0 * dot - q 0 1 * hdet
      have e' : (1 / 3) * q 1 1 = (-1 / 6) * q 0 1 - (k / 2) * q 0 0 := by
        linear_combination -(q 1 1) * n0 + q 0 1 * dot + q 0 0 * hdet
      have h1x : q 1 0 = -(Real.sin θ * k) := by
        linear_combination 3 * e - (1 / 2) * h0x + (3 * k / 2) * h0y - (Real.cos θ / 4) * hk
      have h1y : q 1 1 = Real.cos θ * k := by
        linear_combination 3 * e' - (1 / 2) * h0y - (3 * k / 2) * h0x - (Real.sin θ / 4) * hk
      refine ⟨θ, Or.inr (funext fun i => ?_)⟩
      fin_cases i
      · exact hθ.symm
      · show q 1 = rot θ (lagrangeMirror 1)
        apply pt_ext
        · rw [rot_apply_zero, lagM0, lagM1, lag10, L11]; linear_combination h1x
        · rw [rot_apply_one, lagM0, lagM1, lag10, L11]; linear_combination h1y
      · show q 2 = rot θ (lagrangeMirror 2)
        apply pt_ext
        · rw [rot_apply_zero, lagM0, lagM1, lag20, L21]; linear_combination hcx - h0x - h1x
        · rw [rot_apply_one, lagM0, lagM1, lag20, L21]; linear_combination hcy - h0y - h1y
    · -- positive orientation: a rotation of `lagrange0`
      have hdet : q 0 0 * q 1 1 - q 0 1 * q 1 0 = k / 2 := by
        have h1 : 0 < q 0 0 * q 1 1 - q 0 1 * q 1 0 := by linarith
        exact (pow_left_inj₀ h1.le (by positivity) two_ne_zero).mp
          (by linear_combination det2 - hk / 12)
      have hnorm : ‖lagrange0 0‖ = ‖q 0‖ := by
        rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, normsq, normsq,
          lag00, L01, n0]
        linear_combination hk / 12
      obtain ⟨θ, hθ⟩ := exists_rot hnorm
      have h0x : q 0 0 = Real.cos θ * (-(1 / 2)) - Real.sin θ * (k / 2) := by
        rw [← hθ, rot_apply_zero, lag00, L01]
      have h0y : q 0 1 = Real.sin θ * (-(1 / 2)) + Real.cos θ * (k / 2) := by
        rw [← hθ, rot_apply_one, lag00, L01]
      have e : (1 / 3) * q 1 0 = (-1 / 6) * q 0 0 - (k / 2) * q 0 1 := by
        linear_combination -(q 1 0) * n0 + q 0 0 * dot - q 0 1 * hdet
      have e' : (1 / 3) * q 1 1 = (-1 / 6) * q 0 1 + (k / 2) * q 0 0 := by
        linear_combination -(q 1 1) * n0 + q 0 1 * dot + q 0 0 * hdet
      have h1x : q 1 0 = Real.sin θ * k := by
        linear_combination 3 * e - (1 / 2) * h0x - (3 * k / 2) * h0y - (Real.cos θ / 4) * hk
      have h1y : q 1 1 = -(Real.cos θ * k) := by
        linear_combination 3 * e' - (1 / 2) * h0y + (3 * k / 2) * h0x - (Real.sin θ / 4) * hk
      refine ⟨θ, Or.inl (funext fun i => ?_)⟩
      fin_cases i
      · exact hθ.symm
      · show q 1 = rot θ (lagrange0 1)
        apply pt_ext
        · rw [rot_apply_zero, lag10, L11]; linear_combination h1x
        · rw [rot_apply_one, lag10, L11]; linear_combination h1y
      · show q 2 = rot θ (lagrange0 2)
        apply pt_ext
        · rw [rot_apply_zero, lag20, L21]; linear_combination hcx - h0x - h1x
        · rw [rot_apply_one, lag20, L21]; linear_combination hcy - h0y - h1y

/-! ## The converse: `lagrange0` and `euler0` are central -/

lemma accel_two (q : Fin 3 → Pt) : accel 1 (fun _ => 1) q 2 =
    (1 / ‖q 0 - q 2‖ ^ 3) • (q 0 - q 2) + (1 / ‖q 1 - q 2‖ ^ 3) • (q 1 - q 2) := by
  simp [accel, Fin.sum_univ_three]

lemma norm_eq_of_sq {p : Pt} {r : ℝ} (hr : 0 ≤ r) (h : p 0 ^ 2 + p 1 ^ 2 = r ^ 2) : ‖p‖ = r := by
  rw [← pow_left_inj₀ (norm_nonneg _) hr two_ne_zero, normsq, h]

lemma lagrange0_isCentral : IsCentral lagrange0 := by
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = 1 / √3 := ⟨_, rfl⟩
  have hk : 3 * k ^ 2 = 1 := by
    rw [hkdef, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have L01 : lagrange0 0 1 = k / 2 := by rw [lag01, hkdef]
  have L11 : lagrange0 1 1 = -k := by rw [lag11, hkdef]
  have L21 : lagrange0 2 1 = k / 2 := by rw [lag21, hkdef]
  have d : ∀ i j : Fin 3, i ≠ j → ‖lagrange0 j - lagrange0 i‖ = 1 := by
    intro i j hij
    apply norm_eq_of_sq zero_le_one
    simp only [PiLp.sub_apply]
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, lag00, L01, lag10, L11, lag20, L21] <;>
      first | ring1 | linear_combination (3 / 4) * hk
  refine ⟨?_, ?_, 3, ?_⟩
  · rw [Fin.sum_univ_three]
    apply pt_ext <;> simp [lag00, L01, lag10, L11, lag20, L21]; ring
  · intro i j hij h
    have := d i j hij
    rw [h, sub_self, norm_zero] at this
    exact zero_ne_one this
  · have hc : lagrange0 0 + lagrange0 1 + lagrange0 2 = 0 := by
      apply pt_ext <;> simp [lag00, L01, lag10, L11, lag20, L21]; ring
    have hx := congrArg (fun p : Pt => p 0) hc
    have hy := congrArg (fun p : Pt => p 1) hc
    simp only [PiLp.add_apply, PiLp.zero_apply] at hx hy
    intro i
    fin_cases i
    · show accel 1 (fun _ => 1) lagrange0 0 = -3 • lagrange0 0
      rw [accel_zero, d 0 1 (by decide), d 0 2 (by decide)]
      apply pt_ext <;> simp <;> first | linear_combination hx | linear_combination hy
    · show accel 1 (fun _ => 1) lagrange0 1 = -3 • lagrange0 1
      rw [accel_one, d 1 0 (by decide), d 1 2 (by decide)]
      apply pt_ext <;> simp <;> first | linear_combination hx | linear_combination hy
    · show accel 1 (fun _ => 1) lagrange0 2 = -3 • lagrange0 2
      rw [accel_two, d 2 0 (by decide), d 2 1 (by decide)]
      apply pt_ext <;> simp <;> first | linear_combination hx | linear_combination hy

lemma euler0_isCentral : IsCentral euler0 := by
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = 1 / √2 := ⟨_, rfl⟩
  have ha : 0 < a := by rw [hadef]; positivity
  have e00 : euler0 0 0 = -a := by rw [hadef]; rfl
  have e01 : euler0 0 1 = 0 := rfl
  have e10 : euler0 1 0 = 0 := rfl
  have e11 : euler0 1 1 = 0 := rfl
  have e20 : euler0 2 0 = a := by rw [hadef]; rfl
  have e21 : euler0 2 1 = 0 := rfl
  have dist : ∀ i j : Fin 3, ‖euler0 j - euler0 i‖ ^ 2
      = (euler0 j 0 - euler0 i 0) ^ 2 + (euler0 j 1 - euler0 i 1) ^ 2 := by
    intro i j; rw [normsq]; simp
  have d01 : ‖euler0 1 - euler0 0‖ = a := by
    rw [← pow_left_inj₀ (norm_nonneg _) ha.le two_ne_zero, dist, e00, e01, e10, e11]; ring
  have d10 : ‖euler0 0 - euler0 1‖ = a := by rw [norm_sub_rev, d01]
  have d12 : ‖euler0 2 - euler0 1‖ = a := by
    rw [← pow_left_inj₀ (norm_nonneg _) ha.le two_ne_zero, dist, e20, e21, e10, e11]; ring
  have d21 : ‖euler0 1 - euler0 2‖ = a := by rw [norm_sub_rev, d12]
  have d02 : ‖euler0 2 - euler0 0‖ = 2 * a := by
    rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, dist, e20, e21, e00, e01]
    ring
  have d20 : ‖euler0 0 - euler0 2‖ = 2 * a := by rw [norm_sub_rev, d02]
  refine ⟨?_, ?_, 5 / (4 * a ^ 3), ?_⟩
  · rw [Fin.sum_univ_three]; exact sum_euler0
  · intro i j hij h
    have hz : ‖euler0 j - euler0 i‖ = 0 := by rw [h, sub_self, norm_zero]
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, d01, d10, d12, d21, d02, d20] at hz <;>
      linarith
  · intro i
    fin_cases i
    · show accel 1 (fun _ => 1) euler0 0 = -(5 / (4 * a ^ 3)) • euler0 0
      rw [accel_zero, d01, d02]
      apply pt_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, e00, e10, e20]
        field_simp; try ring
      · simp [e01, e11, e21]
    · show accel 1 (fun _ => 1) euler0 1 = -(5 / (4 * a ^ 3)) • euler0 1
      rw [accel_one, d10, d12]
      apply pt_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, e00, e10, e20]
        ring
      · simp [e01, e11, e21]
    · show accel 1 (fun _ => 1) euler0 2 = -(5 / (4 * a ^ 3)) • euler0 2
      rw [accel_two, d20, d21]
      apply pt_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, e00, e10, e20]
        field_simp; try ring
      · simp [e01, e11, e21]

end

end CollinearScattering.CentralConfigs
