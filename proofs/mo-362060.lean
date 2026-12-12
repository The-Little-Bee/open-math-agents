import OMAStatements.S_mo_362060

open Polynomial

namespace OMA.S_mo_362060

lemma factors_monic (m : ℕ) (v : Fin m → ℂ) : (factors m v).Monic :=
  monic_prod_X_sub_C _ _

lemma factors_natDegree (m : ℕ) (v : Fin m → ℂ) : (factors m v).natDegree = m := by
  unfold factors
  rw [natDegree_prod_of_monic]
  · simp
  · intro i _; exact monic_X_sub_C _

lemma crit_natDegree (n m : ℕ) (v : Fin m → ℂ) (hm : 0 < m) (hmn : m < n) :
    (criticalPart n m v).natDegree = m := by
  have hA := factors_natDegree m v
  have hAm := factors_monic m v
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold criticalPart
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans hA.le
    · refine (natDegree_mul_le).trans ?_
      have := natDegree_derivative_le (factors m v)
      rw [hA] at this
      have h1 : (X : ℂ[X]).natDegree ≤ 1 := natDegree_X_le
      omega
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    unfold criticalPart
    rw [coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative]
    have hc : (factors (m'+1) v).coeff (m'+1) = 1 := by
      have := hAm.leadingCoeff; rwa [leadingCoeff, hA] at this
    rw [hc]
    push_cast
    have : ((n - (m'+1) : ℕ) : ℂ) + ((m' : ℂ) + 1) = (n : ℂ) := by
      rw [show ((m' : ℂ) + 1) = ((m'+1 : ℕ) : ℂ) by push_cast; ring, ← Nat.cast_add]
      congr 1; omega
    rw [mul_one, one_mul, this]
    exact_mod_cast (by omega : n ≠ 0)

lemma deriv_base (n m : ℕ) (v : Fin m → ℂ) (hmn : m < n) :
    (basePoly n m v).derivative = X ^ (n - m - 1) * criticalPart n m v := by
  unfold basePoly criticalPart
  obtain ⟨k, hk⟩ : ∃ k, n - m = k + 1 := ⟨n - m - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel, derivative_mul, derivative_X_pow, Nat.add_sub_cancel]
  simp only [map_natCast, pow_succ]
  ring

end OMA.S_mo_362060

open OMA.S_mo_362060 in
theorem OMA.solution : type_of% @OMA.S_mo_362060.main := by
  intro n m v hm hmn
  have hcard : (criticalPart n m v).roots.card = m := by
    rw [IsAlgClosed.card_roots_eq_natDegree, crit_natDegree n m v hm hmn]
  refine ⟨?_, ?_, ?_⟩
  · exact monic_multiset_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  · unfold criticalValues
    rw [natDegree_multiset_prod_of_monic]
    · simp [hcard]
    · intro f hf
      simp only [Multiset.mem_map] at hf
      obtain ⟨w, _, rfl⟩ := hf
      exact monic_X_sub_C _
  · intro z hz
    have hQ0 : criticalPart n m v ≠ 0 := by
      intro h; have := crit_natDegree n m v hm hmn; rw [h] at this; simp at this; omega
    unfold criticalValues shiftedPoly
    rw [eval_multiset_prod, Multiset.map_map, Ne, Multiset.prod_eq_zero_iff]
    simp only [Multiset.mem_map, Function.comp, eval_sub, eval_X, eval_C, mem_roots hQ0,
      IsRoot.def, derivative_sub, derivative_C, sub_zero, deriv_base n m v hmn, eval_mul,
      eval_pow]
    constructor
    · rintro h ⟨w, hw, hz'⟩
      exact h w (by rw [← sub_eq_zero.mp hz']; ring) (by rw [hw, mul_zero])
    · rintro h w h1 h2
      apply h
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exfalso
        have hw : w = 0 := pow_eq_zero_iff'.mp h3 |>.1
        subst hw
        unfold basePoly at h1
        simp [zero_pow (show n - m ≠ 0 by omega)] at h1
        exact hz h1.1
      · exact ⟨w, h3, by rw [sub_eq_zero.mp h1]; ring⟩
