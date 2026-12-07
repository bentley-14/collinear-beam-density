/-
The target theorem `CollinearOpenImage n`, for every `n`: relabel the bodies so that the speeds
increase, normalize the beam direction, and apply `open_image_ordered`.
-/
import CollinearScattering.OpenImageOrdered

open Filter Topology Set

namespace CollinearScattering

variable {n : ℕ} {G : ℝ} {m : Fin n → ℝ}

theorem accel_relabel (σ : Equiv.Perm (Fin n)) (x : Fin n → Pt) (i : Fin n) :
    accel G (m ∘ σ) (x ∘ σ) i = accel G m x (σ i) := by
  unfold accel
  congr 1
  rw [← Equiv.sum_comp σ
    (fun j => if j = σ i then (0 : Pt) else (m j / ‖x j - x (σ i)‖ ^ 3) • (x j - x (σ i)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [σ.injective.eq_iff]

theorem IsSolution.relabel {q p : ℝ → Fin n → Pt} (σ : Equiv.Perm (Fin n))
    (h : IsSolution G (m ∘ σ) q p) :
    IsSolution G m (fun t i => q t (σ.symm i)) (fun t i => p t (σ.symm i)) := by
  refine ⟨fun t i j hij => ?_, fun t i => h.velocity t (σ.symm i), fun t i => ?_⟩
  · exact h.collisionFree t _ _ fun hh => hij (σ.symm.injective hh)
  · have h1 := h.newton t (σ.symm i)
    have h2 := accel_relabel (G := G) (m := m) σ (fun i => q t (σ.symm i)) (σ.symm i)
    have e1 : (fun i => q t (σ.symm i)) ∘ σ = q t := by
      funext j; simp
    rw [e1, Equiv.apply_symm_apply] at h2
    rw [← h2]
    exact h1

theorem Scatters.relabel {a b : Fin n → Pt} (σ : Equiv.Perm (Fin n))
    (h : Scatters G (m ∘ σ) (a ∘ σ) (b ∘ σ)) : Scatters G m a b := by
  obtain ⟨q, p, hsol, hpast, hfut⟩ := h
  refine ⟨_, _, hsol.relabel σ, fun i => ?_, fun i => ?_⟩
  · have := hpast (σ.symm i)
    simpa using this
  · have := hfut (σ.symm i)
    simpa using this

theorem mem_energySphere_relabel (σ : Equiv.Perm (Fin n)) (a c : Fin n → Pt) :
    c ∘ σ ∈ EnergySphere (m ∘ σ) (a ∘ σ) ↔ c ∈ EnergySphere m a := by
  have s1 : ∑ i, (m ∘ σ) i • (c ∘ σ) i = ∑ i, m i • c i :=
    Equiv.sum_comp σ (fun i => m i • c i)
  have s2 : ∑ i, (m ∘ σ) i * ‖(c ∘ σ) i‖ ^ 2 = ∑ i, m i * ‖c i‖ ^ 2 :=
    Equiv.sum_comp σ (fun i => m i * ‖c i‖ ^ 2)
  have s3 : ∑ i, (m ∘ σ) i * ‖(a ∘ σ) i‖ ^ 2 = ∑ i, m i * ‖a i‖ ^ 2 :=
    Equiv.sum_comp σ (fun i => m i * ‖a i‖ ^ 2)
  unfold EnergySphere
  simp only [mem_setOf_eq, s1, s2, s3]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h i j hij => ?_, fun h i j hij => ?_⟩)
  · have := h (σ.symm i) (σ.symm j) fun hh => hij (σ.symm.injective hh)
    simpa using this
  · exact h (σ i) (σ j) fun hh => hij (σ.injective hh)

/-- **The collinear case of the open-image theorem, for every number of bodies.**
For `n ≥ 3` bodies in the plane with positive masses and a centred parallel incoming beam with
pairwise distinct velocities, the set of outgoing velocities reachable by collision-free
solutions of Newton's equations contains a nonempty relatively open subset of the momentum
and energy sphere. -/
theorem collinearOpenImage (n : ℕ) : CollinearOpenImage n := by
  intro hn G m a hG hm hmom hcol
  obtain ⟨e, v, he, hv, hav⟩ := hcol
  have hen : 0 < ‖e‖ := norm_pos_iff.mpr he
  obtain ⟨e', he'⟩ : ∃ e' : Pt, e' = ‖e‖⁻¹ • e := ⟨_, rfl⟩
  have he'n : ‖e'‖ = 1 := by
    rw [he', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hen.ne']
  obtain ⟨v', hv'⟩ : ∃ v' : Fin n → ℝ, v' = fun i => ‖e‖ * v i := ⟨_, rfl⟩
  have hv'inj : Function.Injective v' := by
    intro i j hij
    rw [hv'] at hij
    exact hv (mul_left_cancel₀ hen.ne' hij)
  have hav' : ∀ i, a i = v' i • e' := by
    intro i
    rw [hav, hv', he', smul_smul]
    congr 1
    field_simp
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), σ = Tuple.sort v' := ⟨_, rfl⟩
  have hstrict : StrictMono (v' ∘ σ) := by
    rw [hσ]
    exact (Tuple.monotone_sort v').strictMono_of_injective (hv'inj.comp (Tuple.sort v').injective)
  have hbeam : beam e' (v' ∘ σ) = a ∘ σ := by
    funext i
    simp only [beam, Function.comp_apply, hav']
  have hmom' : ∑ i, (m ∘ σ) i • beam e' (v' ∘ σ) i = 0 := by
    rw [hbeam]
    exact (Equiv.sum_comp σ (fun i => m i • a i)).trans hmom
  obtain ⟨U', hU', hne, hsub⟩ := open_image_ordered hn hG (m := m ∘ σ) (v := v' ∘ σ)
    (fun i => hm (σ i)) he'n hstrict hmom'
  rw [hbeam] at hne hsub
  refine ⟨(fun c : Fin n → Pt => c ∘ σ) ⁻¹' U',
    hU'.preimage (continuous_pi fun i => continuous_apply (σ i)), ?_, ?_⟩
  · obtain ⟨c', hc'U, hc'E⟩ := hne
    have e1 : (c' ∘ σ.symm) ∘ σ = c' := by funext i; simp
    refine ⟨c' ∘ σ.symm, ?_, ?_⟩
    · show (c' ∘ σ.symm) ∘ σ ∈ U'
      rw [e1]; exact hc'U
    · rw [← mem_energySphere_relabel σ, e1]; exact hc'E
  · rintro c ⟨hcU, hcE⟩
    have h1 : c ∘ σ ∈ U' ∩ EnergySphere (m ∘ σ) (a ∘ σ) :=
      ⟨hcU, (mem_energySphere_relabel σ a c).mpr hcE⟩
    exact Scatters.relabel σ (hsub h1)

end CollinearScattering
