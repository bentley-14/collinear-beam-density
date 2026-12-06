/-
The encounter lemma, part 1: bounds on a window during which the pair `(α, β)` stays at
distance at least `ρ₁` and the third body `γ` at distance at least `Dh` from both.
The two-body invariants of the pair drift by amounts proportional to the tidal bound
`pbar = 2 G m_γ / Dh²`.
-/
import CollinearScattering.PairForce
import CollinearScattering.WeakRegime
import CollinearScattering.EccFar

open Filter Topology Set

namespace CollinearScattering

section Calc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_sub_le_mul_of_deriv_le {f f' : ℝ → E} {c s t : ℝ} (hst : s ≤ t)
    (hf : ∀ x ∈ Icc s t, HasDerivAt f (f' x) x) (hb : ∀ x ∈ Icc s t, ‖f' x‖ ≤ c) :
    ‖f t - f s‖ ≤ c * (t - s) := by
  have key := norm_sub_le_of_norm_deriv_le (f := f) (f' := f') (B := fun y => c * y)
    (B' := fun _ => c) hst hf (fun x _ => by simpa using (hasDerivAt_id x).const_mul c) hb
  beta_reduce at key
  have e : c * t - c * s = c * (t - s) := by ring
  linarith

end Calc

/-- Separation of three bodies: the pair by `ρ`, the third body from both by `D`. -/
def Sep3 (x : Fin 3 → Pt) (ρ D : ℝ) (α β γ : Fin 3) : Prop :=
  ρ ≤ ‖x β - x α‖ ∧ D ≤ ‖x γ - x α‖ ∧ D ≤ ‖x γ - x β‖

theorem Sep3.all {x : Fin 3 → Pt} {ρ D rc : ℝ} {α β γ : Fin 3} (h : Sep3 x ρ D α β γ)
    (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ) (h1 : rc ≤ ρ) (h2 : rc ≤ D) :
    ∀ i j, i ≠ j → rc ≤ ‖x j - x i‖ := by
  obtain ⟨a, b, c⟩ := h
  intro i j hij
  rcases mem_three hαβ hβγ hαγ i with hi | hi | hi <;>
    rcases mem_three hαβ hβγ hαγ j with hj | hj | hj <;> subst hi <;> subst hj
  · exact absurd rfl hij
  · linarith
  · linarith
  · rw [norm_sub_rev]; linarith
  · exact absurd rfl hij
  · linarith
  · rw [norm_sub_rev]; linarith
  · rw [norm_sub_rev]; linarith
  · exact absurd rfl hij

variable {G rc : ℝ} {m : Fin 3 → ℝ} {X : ℝ → PS 3} {α β γ : Fin 3}

/-- Relative position and velocity of the pair `(α, β)`. -/
noncomputable def relPos (X : ℝ → PS 3) (α β : Fin 3) (t : ℝ) : Pt := (X t).1 β - (X t).1 α

noncomputable def relVel (X : ℝ → PS 3) (α β : Fin 3) (t : ℝ) : Pt := (X t).2 β - (X t).2 α

theorem hasDerivAt_pos (hX : IsCutSolution G m rc X) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => (X s).1 i) ((X t).2 i) t :=
  hasDerivAt_pi.1 (hX.hasDerivAt_fst t) i

theorem hasDerivAt_vel (hX : IsCutSolution G m rc X) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => (X s).2 i) (accelCut G m rc (X t).1 i) t :=
  hasDerivAt_pi.1 (hX.hasDerivAt_snd t) i

theorem hasDerivAt_relPos (hX : IsCutSolution G m rc X) (t : ℝ) :
    HasDerivAt (relPos X α β) (relVel X α β t) t :=
  (hasDerivAt_pos hX β t).sub (hasDerivAt_pos hX α t)

/-- While separated, the relative velocity obeys the perturbed two-body equation. -/
theorem hasDerivAt_relVel (hX : IsCutSolution G m rc X) (hαβ : α ≠ β) (hβγ : β ≠ γ)
    (hαγ : α ≠ γ) {ρ D : ℝ} (h1 : rc ≤ ρ) (h2 : rc ≤ D) {t : ℝ}
    (hs : Sep3 (X t).1 ρ D α β γ) :
    HasDerivAt (relVel X α β)
      (-(G * (m α + m β)) • pairKernel (relPos X α β t) + tidal G m (X t).1 α β γ) t := by
  have h := (hasDerivAt_vel hX β t).sub (hasDerivAt_vel hX α t)
  rw [accelCut_eq (hs.all hαβ hβγ hαγ h1 h2), rel_accel hαβ hβγ hαγ] at h
  exact h

/-- Mass-weighted momentum and position of the pair `(α, β)`. -/
noncomputable def pairMom (m : Fin 3 → ℝ) (X : ℝ → PS 3) (α β : Fin 3) (t : ℝ) : Pt :=
  m α • (X t).2 α + m β • (X t).2 β

noncomputable def pairPos (m : Fin 3 → ℝ) (X : ℝ → PS 3) (α β : Fin 3) (t : ℝ) : Pt :=
  m α • (X t).1 α + m β • (X t).1 β

theorem hasDerivAt_pairPos (hX : IsCutSolution G m rc X) (t : ℝ) :
    HasDerivAt (pairPos m X α β) (pairMom m X α β t) t :=
  ((hasDerivAt_pos hX α t).const_smul (m α)).add ((hasDerivAt_pos hX β t).const_smul (m β))

theorem hasDerivAt_pairMom (hX : IsCutSolution G m rc X) (hαβ : α ≠ β) (hβγ : β ≠ γ)
    (hαγ : α ≠ γ) {ρ D : ℝ} (h1 : rc ≤ ρ) (h2 : rc ≤ D) {t : ℝ}
    (hs : Sep3 (X t).1 ρ D α β γ) :
    HasDerivAt (pairMom m X α β)
      (m α • accel G m (X t).1 α + m β • accel G m (X t).1 β) t := by
  have h := ((hasDerivAt_vel hX α t).const_smul (m α)).add
    ((hasDerivAt_vel hX β t).const_smul (m β))
  rw [accelCut_eq (hs.all hαβ hβγ hαγ h1 h2)] at h
  exact h

theorem hasDerivAt_vel_third (hX : IsCutSolution G m rc X) (hαβ : α ≠ β) (hβγ : β ≠ γ)
    (hαγ : α ≠ γ) {ρ D : ℝ} (h1 : rc ≤ ρ) (h2 : rc ≤ D) {t : ℝ}
    (hs : Sep3 (X t).1 ρ D α β γ) :
    HasDerivAt (fun s => (X s).2 γ) (accel G m (X t).1 γ) t := by
  have h := hasDerivAt_vel hX γ t
  rw [accelCut_eq (hs.all hαβ hβγ hαγ h1 h2)] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- Bounds on a window where the separations and a cap on the relative speed hold. All
constants are passed with their defining equations. -/
theorem enc_bounds (hX : IsCutSolution G m rc X) (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ)
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) {ρ₁ Dh : ℝ} (hρ : 0 < ρ₁) (hD : 0 < Dh)
    (h1 : rc ≤ ρ₁) (h2 : rc ≤ Dh) {t₀ t W : ℝ} (ht0 : t₀ ≤ t) (htW : t - t₀ ≤ W)
    (hsep : ∀ τ ∈ Icc t₀ t, Sep3 (X τ).1 ρ₁ Dh α β γ)
    {wcap : ℝ} (hcap : ∀ τ ∈ Icc t₀ t, ‖relVel X α β τ‖ ≤ wcap)
    {μ pbar rmax aγ ac : ℝ} (hμ : μ = G * (m α + m β))
    (hp : pbar = G * m γ * (2 * (Dh ^ 2)⁻¹))
    (hrm : rmax = ‖relPos X α β t₀‖ + wcap * W)
    (haγ : aγ = G * (m α + m β) * (Dh ^ 2)⁻¹)
    (hac : ac = G * m γ * ((m α + m β) * (Dh ^ 2)⁻¹)) :
    ‖relPos X α β t‖ ≤ rmax ∧
    |kEnergy μ (relPos X α β t) (relVel X α β t)
        - kEnergy μ (relPos X α β t₀) (relVel X α β t₀)| ≤ 2 * wcap * pbar * W ∧
    |kAng (relPos X α β t) (relVel X α β t)
        - kAng (relPos X α β t₀) (relVel X α β t₀)| ≤ rmax * pbar * W ∧
    ‖eccV μ (relPos X α β t) (relVel X α β t)
        - eccV μ (relPos X α β t₀) (relVel X α β t₀)‖ ≤ 2 * rmax * wcap * pbar * W ∧
    ‖(X t).2 γ - (X t₀).2 γ‖ ≤ aγ * W ∧
    ‖(X t).1 γ - ((X t₀).1 γ + (t - t₀) • (X t₀).2 γ)‖ ≤ aγ * W * W ∧
    ‖pairMom m X α β t - pairMom m X α β t₀‖ ≤ ac * W ∧
    ‖pairPos m X α β t - (pairPos m X α β t₀ + (t - t₀) • pairMom m X α β t₀)‖
      ≤ ac * W * W := by
  have hW : 0 ≤ W := le_trans (by linarith) htW
  have hμ0 : 0 ≤ μ := by rw [hμ]; have := hm α; have := hm β; positivity
  have hp0 : 0 ≤ pbar := by rw [hp]; have := hm γ; positivity
  have htmem0 : t₀ ∈ Icc t₀ t := left_mem_Icc.mpr ht0
  have hwc0 : 0 ≤ wcap := (norm_nonneg _).trans (hcap t₀ htmem0)
  have hrm0 : 0 ≤ rmax := by rw [hrm]; positivity
  have haγ0 : 0 ≤ aγ := by rw [haγ]; have := hm α; have := hm β; positivity
  have hac0 : 0 ≤ ac := by rw [hac]; have := hm α; have := hm β; have := hm γ; positivity
  have hne : ∀ τ ∈ Icc t₀ t, relPos X α β τ ≠ 0 := fun τ hτ =>
    norm_pos_iff.mp (lt_of_lt_of_le hρ (hsep τ hτ).1)
  have hpi : ∀ τ ∈ Icc t₀ t, ‖tidal G m (X τ).1 α β γ‖ ≤ pbar := fun τ hτ => by
    rw [hp]; exact norm_tidal_le hG hm hD (hsep τ hτ).2.1 (hsep τ hτ).2.2
  have hwd : ∀ τ ∈ Icc t₀ t, HasDerivAt (relVel X α β)
      (-μ • pairKernel (relPos X α β τ) + tidal G m (X τ).1 α β γ) τ := fun τ hτ => by
    rw [hμ]; exact hasDerivAt_relVel hX hαβ hβγ hαγ h1 h2 (hsep τ hτ)
  have hsub : ∀ {τ s : ℝ}, τ ∈ Icc t₀ t → s ∈ Icc t₀ τ → s ∈ Icc t₀ t := fun hτ hs =>
    ⟨hs.1, hs.2.trans hτ.2⟩
  have hrb : ∀ τ ∈ Icc t₀ t, ‖relPos X α β τ‖ ≤ rmax := by
    intro τ hτ
    have key := norm_sub_le_mul_of_deriv_le (c := wcap) hτ.1
      (fun s _ => hasDerivAt_relPos hX s) (fun s hs => hcap s (hsub hτ hs))
    have h3 : ‖relPos X α β τ‖ ≤ ‖relPos X α β τ - relPos X α β t₀‖ + ‖relPos X α β t₀‖ := by
      calc ‖relPos X α β τ‖ = ‖(relPos X α β τ - relPos X α β t₀) + relPos X α β t₀‖ := by
            congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have h4 : wcap * (τ - t₀) ≤ wcap * W :=
      mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hwc0
    rw [hrm]; linarith
  have htmem : t ∈ Icc t₀ t := right_mem_Icc.mpr ht0
  have hτW : ∀ c : ℝ, 0 ≤ c → c * (t - t₀) ≤ c * W := fun c hc =>
    mul_le_mul_of_nonneg_left htW hc
  -- third body velocity on the window
  have hvγ : ∀ τ ∈ Icc t₀ t, ‖(X τ).2 γ - (X t₀).2 γ‖ ≤ aγ * W := by
    intro τ hτ
    have key := norm_sub_le_mul_of_deriv_le (f := fun s => (X s).2 γ) (c := aγ) hτ.1
      (fun s hs => hasDerivAt_vel_third hX hαβ hβγ hαγ h1 h2 (hsep s (hsub hτ hs)))
      (fun s hs => by
        rw [haγ]
        exact norm_accel_third_le hαβ hβγ hαγ hG hm hD (hsep s (hsub hτ hs)).2.1
          (hsep s (hsub hτ hs)).2.2)
    exact key.trans (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) haγ0)
  have hpm : ∀ τ ∈ Icc t₀ t, ‖pairMom m X α β τ - pairMom m X α β t₀‖ ≤ ac * W := by
    intro τ hτ
    have key := norm_sub_le_mul_of_deriv_le (f := pairMom m X α β) (c := ac) hτ.1
      (fun s hs => hasDerivAt_pairMom hX hαβ hβγ hαγ h1 h2 (hsep s (hsub hτ hs)))
      (fun s hs => by
        rw [hac]
        exact norm_com_accel_le hαβ hβγ hαγ hG hm hD (hsep s (hsub hτ hs)).2.1
          (hsep s (hsub hτ hs)).2.2)
    exact key.trans (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hac0)
  refine ⟨hrb t htmem, ?_, ?_, ?_, hvγ t htmem, ?_, hpm t htmem, ?_⟩
  · have key := norm_sub_le_mul_of_deriv_le
      (f := fun τ => kEnergy μ (relPos X α β τ) (relVel X α β τ)) (c := 2 * wcap * pbar) ht0
      (fun s hs => hasDerivAt_kEnergy_pert (r := relPos X α β) (w := relVel X α β)
        (π := fun τ => tidal G m (X τ).1 α β γ) (hasDerivAt_relPos hX s) (hwd s hs) (hne s hs))
      (fun s hs => by
        have a := hcap s hs
        have b := hpi s hs
        have h5 : |(inner ℝ (relVel X α β s) (tidal G m (X s).1 α β γ) : ℝ)| ≤ wcap * pbar :=
          (abs_real_inner_le_norm (relVel X α β s) (tidal G m (X s).1 α β γ)).trans
            (mul_le_mul a b (norm_nonneg _) hwc0)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        linarith)
    rw [Real.norm_eq_abs] at key
    exact key.trans (hτW _ (by positivity))
  · have key := norm_sub_le_mul_of_deriv_le
      (f := fun τ => kAng (relPos X α β τ) (relVel X α β τ)) (c := rmax * pbar) ht0
      (fun s hs => hasDerivAt_kAng_pert (r := relPos X α β) (w := relVel X α β)
        (π := fun τ => tidal G m (X τ).1 α β γ) (hasDerivAt_relPos hX s) (hwd s hs))
      (fun s hs => by
        have h5 := abs_real_inner_le_norm (perp (relPos X α β s)) (tidal G m (X s).1 α β γ)
        rw [norm_perp] at h5
        rw [Real.norm_eq_abs]
        exact h5.trans (mul_le_mul (hrb s hs) (hpi s hs) (norm_nonneg _) hrm0))
    rw [Real.norm_eq_abs] at key
    exact key.trans (hτW _ (by positivity))
  · have key := norm_sub_le_mul_of_deriv_le
      (f := fun τ => eccV μ (relPos X α β τ) (relVel X α β τ)) (c := 2 * rmax * wcap * pbar) ht0
      (fun s hs => hasDerivAt_eccV_pert (r := relPos X α β) (w := relVel X α β)
        (π := fun τ => tidal G m (X τ).1 α β γ) (hasDerivAt_relPos hX s) (hwd s hs) (hne s hs))
      (fun s hs => by
        have h0 := norm_eccV_drift_le (relPos X α β s) (relVel X α β s)
          (tidal G m (X s).1 α β γ)
        have a := hrb s hs
        have b := hcap s hs
        have c := hpi s hs
        have h5 : ‖relPos X α β s‖ * ‖relVel X α β s‖ ≤ rmax * wcap :=
          mul_le_mul a b (norm_nonneg _) hrm0
        have h6 : ‖relPos X α β s‖ * ‖relVel X α β s‖ * ‖tidal G m (X s).1 α β γ‖
            ≤ rmax * wcap * pbar := mul_le_mul h5 c (norm_nonneg _) (by positivity)
        refine h0.trans ?_
        linarith)
    exact key.trans (hτW _ (by positivity))
  · have hd : ∀ s, HasDerivAt (fun s => (X s).1 γ - ((X t₀).1 γ + (s - t₀) • (X t₀).2 γ))
        ((X s).2 γ - (X t₀).2 γ) s := by
      intro s
      have h3 : HasDerivAt (fun s : ℝ => (X t₀).1 γ + (s - t₀) • (X t₀).2 γ) ((X t₀).2 γ) s := by
        have := (((hasDerivAt_id s).sub_const t₀).smul_const ((X t₀).2 γ)).const_add
          ((X t₀).1 γ)
        simpa using this
      exact (hasDerivAt_pos hX γ s).sub h3
    have key := norm_sub_le_mul_of_deriv_le
      (f := fun s => (X s).1 γ - ((X t₀).1 γ + (s - t₀) • (X t₀).2 γ)) (c := aγ * W) ht0
      (fun s _ => hd s) hvγ
    beta_reduce at key
    have e0 : (X t₀).1 γ - ((X t₀).1 γ + (t₀ - t₀) • (X t₀).2 γ) = 0 := by simp
    rw [e0, sub_zero] at key
    exact key.trans (hτW _ (by positivity))
  · have hd : ∀ s, HasDerivAt
        (fun s => pairPos m X α β s - (pairPos m X α β t₀ + (s - t₀) • pairMom m X α β t₀))
        (pairMom m X α β s - pairMom m X α β t₀) s := by
      intro s
      have h3 : HasDerivAt (fun s : ℝ => pairPos m X α β t₀ + (s - t₀) • pairMom m X α β t₀)
          (pairMom m X α β t₀) s := by
        have := (((hasDerivAt_id s).sub_const t₀).smul_const (pairMom m X α β t₀)).const_add
          (pairPos m X α β t₀)
        simpa using this
      exact (hasDerivAt_pairPos hX s).sub h3
    have key := norm_sub_le_mul_of_deriv_le
      (f := fun s => pairPos m X α β s - (pairPos m X α β t₀ + (s - t₀) • pairMom m X α β t₀))
      (c := ac * W) ht0 (fun s _ => hd s) hpm
    beta_reduce at key
    have e0 : pairPos m X α β t₀ - (pairPos m X α β t₀ + (t₀ - t₀) • pairMom m X α β t₀) = 0 := by
      simp
    rw [e0, sub_zero] at key
    exact key.trans (hτW _ (by positivity))

end CollinearScattering
