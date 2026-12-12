import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1
import Mathlib

/-! If `ε ≤ n ‖nα‖` eventually, then with `m + 1 ≥ 1/ε` the hypothesis applies. For `n ≥ 1`,
`|n|_p = p^(-v_p(n))`, so `k n ‖nα‖ < p^(v_p(n))` means `n |n|_p ‖nα‖ < 1/k`. Thus the nonnegative
sequence `n |n|_p ‖nα‖` is frequently below every `1/k`, and its `liminf`, the supremum of its
eventual lower bounds, is `0`. -/

open Filter in
theorem OMA.solution : OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1.H1 := by
  intro h α p hp hε
  obtain ⟨ε, hε0, hev⟩ := hε
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / ε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  have hmε : 1 ≤ (m : ℝ) * ε := by
    rw [div_le_iff₀ hε0] at hm
    linarith
  have key := h α p hp ⟨m + 1, N₀, by omega, fun n hn => by
    have h1 := hN₀ n hn
    push_cast
    nlinarith⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hnonneg : ∀ n : ℕ, 0 ≤ (n : ℝ) * (padicNorm p (n : ℚ) : ℝ) *
      distToNearestInt ((n : ℝ) * α) := by
    intro n
    have h1 : (0 : ℝ) ≤ (padicNorm p (n : ℚ) : ℝ) := by exact_mod_cast padicNorm.nonneg _
    have h2 : 0 ≤ distToNearestInt ((n : ℝ) * α) := abs_nonneg _
    positivity
  have hsmall : ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (n : ℝ) * (padicNorm p (n : ℚ) : ℝ) * distToNearestInt ((n : ℝ) * α) <
        1 / k := by
    intro k hk N
    obtain ⟨n, hn, hlt⟩ := key k (max N 1) hk
    refine ⟨n, le_trans (le_max_left _ _) hn, ?_⟩
    have hn0 : n ≠ 0 := by have := le_trans (le_max_right N 1) hn; omega
    have hnorm : (padicNorm p (n : ℚ) : ℝ) = ((p : ℝ) ^ padicValNat p n)⁻¹ := by
      have : Fact p.Prime := ⟨hp⟩
      rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hn0), padicValRat.of_nat]
      push_cast
      rw [zpow_neg, padicValRat.of_nat, zpow_natCast]
    rw [hnorm]
    have hpv : (0 : ℝ) < (p : ℝ) ^ padicValNat p n := pow_pos hp0 _
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [lt_div_iff₀ hk0]
    calc (n : ℝ) * ((p : ℝ) ^ padicValNat p n)⁻¹ *
          distToNearestInt ((n : ℝ) * α) * k
        = (k * ((n : ℝ) * distToNearestInt ((n : ℝ) * α))) /
            (p : ℝ) ^ padicValNat p n := by field_simp
      _ < 1 := by rw [div_lt_one hpv]; exact hlt
  rw [Filter.liminf_eq]
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨0, Eventually.of_forall hnonneg⟩
  · intro a ha
    by_contra hpos
    push_neg at hpos
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / a)
    have hk1 : 1 ≤ k + 1 := by omega
    obtain ⟨N, hN⟩ := eventually_atTop.mp ha
    obtain ⟨n, hn, hlt⟩ := hsmall (k + 1) hk1 N
    have h1 := hN n hn
    change a ≤ (n : ℝ) * (padicNorm p (n : ℚ) : ℝ) * distToNearestInt ((n : ℝ) * α) at h1
    have h2 : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < a := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hk
      push_cast
      nlinarith
    linarith
  · intro w hw
    exact ⟨0, Eventually.of_forall hnonneg, hw⟩
