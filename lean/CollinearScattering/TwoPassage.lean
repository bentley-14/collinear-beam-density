/-
Kinematics of binary passages: rotations of the plane, the pair-turn map (an idealized close
passage of two bodies, which rotates their relative velocity and keeps their centre of mass
velocity), and the statement `TwoPassageClosure` that every outcome of two successive pair
turns is a limit of real scattering outcomes.
-/
import CollinearScattering.OpenImage
import CollinearScattering.SpeedBands

open Filter Topology Set

namespace CollinearScattering

theorem perp_add (z w : Pt) : perp (z + w) = perp z + perp w := by
  ext i; fin_cases i <;> simp [perp] <;> ring

theorem perp_smul (a : ℝ) (z : Pt) : perp (a • z) = a • perp z := by
  ext i; fin_cases i <;> simp [perp]

theorem perp_sub (z w : Pt) : perp (z - w) = perp z - perp w := by
  ext i; fin_cases i <;> simp [perp] <;> ring

/-- Rotation of the plane by the angle `θ`. -/
noncomputable def rot (θ : ℝ) (z : Pt) : Pt := Real.cos θ • z + Real.sin θ • perp z

theorem rot_add (θ : ℝ) (z w : Pt) : rot θ (z + w) = rot θ z + rot θ w := by
  unfold rot; rw [perp_add]; module

theorem rot_sub (θ : ℝ) (z w : Pt) : rot θ (z - w) = rot θ z - rot θ w := by
  unfold rot; rw [perp_sub]; module

theorem rot_smul (θ a : ℝ) (z : Pt) : rot θ (a • z) = a • rot θ z := by
  unfold rot; rw [perp_smul]; module

theorem rot_zero_vec (θ : ℝ) : rot θ (0 : Pt) = 0 := by
  have := rot_smul θ 0 (0 : Pt)
  simpa using this

theorem norm_rot (θ : ℝ) (z : Pt) : ‖rot θ z‖ = ‖z‖ := by
  have h0 : (inner ℝ (Real.cos θ • z) (Real.sin θ • perp z) : ℝ) = 0 := by
    rw [inner_smul_left, inner_smul_right, real_inner_comm, inner_perp_self]; simp
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [norm_smul, norm_smul, norm_perp, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have h2 : ‖rot θ z‖ * ‖rot θ z‖ = ‖z‖ * ‖z‖ := by
    unfold rot
    rw [h1]
    have hc := Real.cos_sq_add_sin_sq θ
    have e1 : |Real.cos θ| * ‖z‖ * (|Real.cos θ| * ‖z‖) + |Real.sin θ| * ‖z‖ * (|Real.sin θ| * ‖z‖)
        = (|Real.cos θ| ^ 2 + |Real.sin θ| ^ 2) * (‖z‖ * ‖z‖) := by ring
    rw [e1, sq_abs, sq_abs, hc, one_mul]
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp h2

theorem norm_sq_frame {e : Pt} (he : ‖e‖ = 1) (z : Pt) :
    ‖z‖ ^ 2 = (inner ℝ e z : ℝ) ^ 2 + (inner ℝ (perp e) z : ℝ) ^ 2 := by
  have hfe : (inner ℝ (perp e) e : ℝ) = 0 := inner_perp_self e
  have h0 : (inner ℝ ((inner ℝ e z : ℝ) • e) ((inner ℝ (perp e) z : ℝ) • perp e) : ℝ) = 0 := by
    rw [inner_smul_left, inner_smul_right, real_inner_comm (perp e) e, hfe]; simp
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [← frame_expansion he z, norm_smul, norm_smul, he, norm_perp, he, Real.norm_eq_abs,
    Real.norm_eq_abs] at h1
  rw [sq, h1, ← sq_abs (inner ℝ e z : ℝ), ← sq_abs (inner ℝ (perp e) z : ℝ)]
  ring

theorem exists_cos_sin {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  have ha1 : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
  have ha : -1 ≤ a ∧ a ≤ 1 := abs_le.mp (by
    rw [← abs_one]; exact sq_le_sq.mp (by simpa using ha1))
  have hs : Real.sqrt (1 - a ^ 2) = |b| := by
    have : 1 - a ^ 2 = b ^ 2 := by linarith
    rw [this, Real.sqrt_sq_eq_abs]
  rcases le_total 0 b with hb | hb
  · refine ⟨Real.arccos a, Real.cos_arccos ha.1 ha.2, ?_⟩
    rw [Real.sin_arccos, hs, abs_of_nonneg hb]
  · refine ⟨-Real.arccos a, by rw [Real.cos_neg]; exact Real.cos_arccos ha.1 ha.2, ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, hs, abs_of_nonpos hb, neg_neg]

/-- Two vectors of the same length differ by a rotation. -/
theorem exists_rot {x y : Pt} (h : ‖x‖ = ‖y‖) : ∃ θ : ℝ, rot θ x = y := by
  by_cases hx : x = 0
  · have hy : y = 0 := by
      rw [hx, norm_zero] at h
      exact norm_eq_zero.mp h.symm
    exact ⟨0, by rw [hx, hy, rot_zero_vec]⟩
  · have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨e, he⟩ : ∃ e : Pt, e = ‖x‖⁻¹ • x := ⟨_, rfl⟩
    have hen : ‖e‖ = 1 := by
      rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0.ne']
    obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = ‖x‖ := ⟨_, rfl⟩
    have hr : 0 < r := by rw [hrdef]; exact hr0
    have hxe : x = r • e := by
      rw [he, hrdef, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    have hsq := norm_sq_frame hen y
    obtain ⟨θ, hc, hs⟩ := exists_cos_sin (a := (inner ℝ e y : ℝ) / r)
      (b := (inner ℝ (perp e) y : ℝ) / r) (by
        rw [div_pow, div_pow, ← add_div, ← hsq, ← h, ← hrdef]
        exact div_self (pow_ne_zero 2 hr.ne'))
    refine ⟨θ, ?_⟩
    unfold rot
    rw [hc, hs, hxe, perp_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hr.ne',
      div_mul_cancel₀ _ hr.ne']
    exact (frame_expansion hen y).symm

/-- Idealized close passage of bodies `i` and `j`: their relative velocity is rotated by `θ`,
their centre of mass velocity and the third body are unchanged. -/
noncomputable def pairTurn (m : Fin 3 → ℝ) (i j : Fin 3) (θ : ℝ) (a : Fin 3 → Pt) : Fin 3 → Pt :=
  fun l =>
    if l = i then (m i + m j)⁻¹ • (m i • a i + m j • a j) - (m j / (m i + m j)) • rot θ (a j - a i)
    else if l = j then
      (m i + m j)⁻¹ • (m i • a i + m j • a j) + (m i / (m i + m j)) • rot θ (a j - a i)
    else a l

/-- **Far-away outcomes (statement).** Every outcome of two successive idealized passages,
first `i` with `j`, then `j` with `k`, is a limit of outgoing velocities of real scattering
solutions with incoming velocities exactly `a`. -/
def TwoPassageClosure (G : ℝ) (m : Fin 3 → ℝ) (a : Fin 3 → Pt) : Prop :=
  ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ∀ θ φ : ℝ,
    pairTurn m j k φ (pairTurn m i j θ a) ∈ closure {c | Scatters G m a c}

theorem sum_three {M : Type*} [AddCommMonoid M] {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (f : Fin 3 → M) : ∑ l, f l = f i + f j + f k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [Fin.sum_univ_three] <;> abel

theorem exists_median (f : Fin 3 → ℝ) :
    ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ f j ≤ f i ∧ f i ≤ f k := by
  rcases le_total (f 0) (f 1) with h01 | h01 <;> rcases le_total (f 1) (f 2) with h12 | h12 <;>
    rcases le_total (f 0) (f 2) with h02 | h02
  · exact ⟨1, 0, 2, by decide, by decide, by decide, h01, h12⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, h01, h12⟩
  · exact ⟨2, 0, 1, by decide, by decide, by decide, h02, h12⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, h02, h01⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h02⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, h12, h02⟩
  · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, h01⟩
  · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, h01⟩

theorem abs_max_eq_sum {x y z : ℝ} (h : x + y + z = 0) (hx : |x| ≤ |z|) (hy : |y| ≤ |z|) :
    |z| = |x| + |y| := by
  rcases abs_cases x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
    rcases abs_cases y with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
    rcases abs_cases z with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩ <;> linarith

end CollinearScattering
