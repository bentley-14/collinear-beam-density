/-
Linear algebra for the assembly: the block-diagonal linear map built from `Dlin` and `Nlin`,
with identity on the pinned slots, is injective, hence a continuous linear equivalence.
-/
import CollinearScattering.OutcomeScaling

open Filter Topology Set

namespace CollinearScattering

/-- Finitely many smallness conditions `K * g ≤ Y` can be met by one positive `g`. -/
theorem exists_pos_mul_le_list (L : List (ℝ × ℝ)) (h : ∀ p ∈ L, 0 ≤ p.1 ∧ 0 < p.2) :
    ∃ g : ℝ, 0 < g ∧ ∀ p ∈ L, p.1 * g ≤ p.2 := by
  induction L with
  | nil => exact ⟨1, one_pos, fun p hp => by simp at hp⟩
  | cons a L ih =>
    obtain ⟨g₀, hg₀, hL⟩ := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    obtain ⟨ha1, ha2⟩ := h a (List.mem_cons_self)
    refine ⟨min g₀ (a.2 / (a.1 + 1)), lt_min hg₀ (by positivity), fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · have h1 : min g₀ (p.2 / (p.1 + 1)) ≤ p.2 / (p.1 + 1) := min_le_right _ _
      have h2 : p.1 * (p.2 / (p.1 + 1)) ≤ p.2 := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
      exact (mul_le_mul_of_nonneg_left h1 ha1).trans h2
    · have hp1 := (h p (List.mem_cons_of_mem _ hp)).1
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hp1).trans (hL p hp)

variable {n : ℕ}

/-- Parameter space: transverse and longitudinal offsets. -/
abbrev PE (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- Zero the slot `i0`. -/
def mY (i0 : Fin n) (η : Fin n → ℝ) : Fin n → ℝ := fun k => if k = i0 then 0 else η k

/-- Zero the slots `i0` and `i1`. -/
def mX (i0 i1 : Fin n) (ζ : Fin n → ℝ) : Fin n → ℝ :=
  fun k => if k = i0 ∨ k = i1 then 0 else ζ k

theorem norm_mY_le (i0 : Fin n) (η : Fin n → ℝ) : ‖mY i0 η‖ ≤ ‖η‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
  unfold mY
  split_ifs
  · simp
  · exact norm_le_pi_norm η k

theorem norm_mX_le (i0 i1 : Fin n) (ζ : Fin n → ℝ) : ‖mX i0 i1 ζ‖ ≤ ‖ζ‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
  unfold mX
  split_ifs
  · simp
  · exact norm_le_pi_norm ζ k

theorem mY_add (i0 : Fin n) (η η' : Fin n → ℝ) : mY i0 (η + η') = mY i0 η + mY i0 η' := by
  funext k; simp only [mY, Pi.add_apply]; split_ifs <;> simp

theorem mY_sub (i0 : Fin n) (η η' : Fin n → ℝ) : mY i0 (η - η') = mY i0 η - mY i0 η' := by
  funext k; simp only [mY, Pi.sub_apply]; split_ifs <;> simp

theorem mY_smul (i0 : Fin n) (a : ℝ) (η : Fin n → ℝ) : mY i0 (a • η) = a • mY i0 η := by
  funext k; simp only [mY, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem mX_add (i0 i1 : Fin n) (ζ ζ' : Fin n → ℝ) :
    mX i0 i1 (ζ + ζ') = mX i0 i1 ζ + mX i0 i1 ζ' := by
  funext k; simp only [mX, Pi.add_apply]; split_ifs <;> simp

theorem mX_sub (i0 i1 : Fin n) (ζ ζ' : Fin n → ℝ) :
    mX i0 i1 (ζ - ζ') = mX i0 i1 ζ - mX i0 i1 ζ' := by
  funext k; simp only [mX, Pi.sub_apply]; split_ifs <;> simp

theorem mX_smul (i0 i1 : Fin n) (a : ℝ) (ζ : Fin n → ℝ) :
    mX i0 i1 (a • ζ) = a • mX i0 i1 ζ := by
  funext k; simp only [mX, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem Dlin_add (m v η η' : Fin n → ℝ) (k : Fin n) :
    Dlin m v (η + η') k = Dlin m v η k + Dlin m v η' k := by
  unfold Dlin
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.add_apply]
  split_ifs <;> ring

theorem Dlin_smul (m v : Fin n → ℝ) (a : ℝ) (η : Fin n → ℝ) (k : Fin n) :
    Dlin m v (a • η) k = a * Dlin m v η k := by
  unfold Dlin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem Nlin_add (m v ζ ζ' : Fin n → ℝ) (k : Fin n) :
    Nlin m v (ζ + ζ') k = Nlin m v ζ k + Nlin m v ζ' k := by
  unfold Nlin
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold nTerm sig
  simp only [Pi.add_apply]
  split_ifs <;> ring

theorem Nlin_smul (m v : Fin n → ℝ) (a : ℝ) (ζ : Fin n → ℝ) (k : Fin n) :
    Nlin m v (a • ζ) k = a * Nlin m v ζ k := by
  unfold Nlin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold nTerm sig
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The block-diagonal linear map, with identity on the pinned slots. -/
noncomputable def Afun (m v : Fin n → ℝ) (e : Pt) (i0 i1 : Fin n) (θ : PE n) : PE n :=
  (fun k => if k = i0 then θ.1 k else Dlin m v (mY i0 θ.1) k,
   fun k => if k = i0 ∨ k = i1 then θ.2 k else J0 e * Nlin m v (mX i0 i1 θ.2) k)

theorem Afun_isLinear (m v : Fin n → ℝ) (e : Pt) (i0 i1 : Fin n) :
    IsLinearMap ℝ (Afun m v e i0 i1) := by
  constructor
  · intro θ θ'
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · simp only [Afun, Prod.fst_add, Pi.add_apply, mY_add, Dlin_add]
      split_ifs <;> rfl
    · simp only [Afun, Prod.snd_add, Pi.add_apply, mX_add, Nlin_add]
      split_ifs
      · rfl
      · ring
  · intro a θ
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · simp only [Afun, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mY_smul, Dlin_smul]
      split_ifs <;> rfl
    · simp only [Afun, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mX_smul, Nlin_smul]
      split_ifs
      · rfl
      · ring

theorem Afun_injective {m v : Fin n → ℝ} {e : Pt} (he : ‖e‖ = 1) (hm : ∀ i, 0 < m i)
    (hv : StrictMono v) {i0 i1 : Fin n} (h01 : i0 < i1) {θ : PE n}
    (h : Afun m v e i0 i1 θ = 0) : θ = 0 := by
  have h1 : ∀ k, (if k = i0 then θ.1 k else Dlin m v (mY i0 θ.1) k) = 0 := fun k =>
    congrFun (congrArg Prod.fst h) k
  have h2 : ∀ k, (if k = i0 ∨ k = i1 then θ.2 k else J0 e * Nlin m v (mX i0 i1 θ.2) k) = 0 :=
    fun k => congrFun (congrArg Prod.snd h) k
  -- transverse part
  have hη0 : θ.1 i0 = 0 := by have := h1 i0; simpa using this
  have hηz : mY i0 θ.1 = 0 := by
    by_contra hne
    have hpos := laplacianForm_pos_of_pinned
      (c := fun k l => m k * m l * (2 / ((v l - v k) ^ 2 * |v l - v k|)))
      (fun k l hkl => by
        have hvkl : v l - v k ≠ 0 := sub_ne_zero.mpr fun hh => hkl (hv.injective hh).symm
        have := hm k; have := hm l
        have : 0 < |v l - v k| := abs_pos.mpr hvkl
        positivity)
      (y := mY i0 θ.1) (i0 := i0) (by simp [mY]) hne
    rw [← Dlin_form] at hpos
    have hzero : ∑ k, m k * mY i0 θ.1 k * Dlin m v (mY i0 θ.1) k = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = i0
      · simp [mY, hk]
      · have := h1 k
        rw [if_neg hk] at this
        rw [this, mul_zero]
    linarith
  have hη : θ.1 = 0 := by
    funext k
    by_cases hk : k = i0
    · rw [hk, hη0]; rfl
    · have := congrFun hηz k
      simpa [mY, hk] using this
  -- longitudinal part
  have hζ0 : θ.2 i0 = 0 := by have := h2 i0; simpa using this
  have hζ1 : θ.2 i1 = 0 := by have := h2 i1; simpa using this
  have hζz : mX i0 i1 θ.2 = 0 := by
    by_contra hne
    have hneg := timingForm_neg_of_pinned (x := mX i0 i1 θ.2) hm hv h01 (by simp [mX])
      (by simp [mX]) hne
    rw [← Nlin_form hv] at hneg
    have hzero : ∑ k, m k * mX i0 i1 θ.2 k * Nlin m v (mX i0 i1 θ.2) k = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = i0 ∨ k = i1
      · simp [mX, hk]
      · have := h2 k
        rw [if_neg hk] at this
        have hN := (mul_eq_zero.mp this).resolve_left (J0_pos he).ne'
        rw [hN, mul_zero]
    linarith
  have hζ : θ.2 = 0 := by
    funext k
    by_cases hk : k = i0 ∨ k = i1
    · rcases hk with hk | hk
      · rw [hk, hζ0]; rfl
      · rw [hk, hζ1]; rfl
    · have := congrFun hζz k
      simpa [mX, hk] using this
  exact Prod.ext hη hζ

/-- The block-diagonal map as a continuous linear equivalence. -/
theorem exists_Aequiv {m v : Fin n → ℝ} {e : Pt} (he : ‖e‖ = 1) (hm : ∀ i, 0 < m i)
    (hv : StrictMono v) {i0 i1 : Fin n} (h01 : i0 < i1) :
    ∃ AL : PE n ≃L[ℝ] PE n, ∀ θ, AL θ = Afun m v e i0 i1 θ := by
  let Al : PE n →ₗ[ℝ] PE n := (Afun_isLinear m v e i0 i1).mk' _
  have hinj : Function.Injective Al := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro θ hθ
    exact Afun_injective he hm hv h01 hθ
  exact ⟨(LinearEquiv.ofInjectiveEndo Al hinj).toContinuousLinearEquiv, fun θ => rfl⟩

end CollinearScattering
