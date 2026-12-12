import Part00
import Part01
import Part02
import Part03
import Part04
import Part05
import Part06
import Part07
import Part08
import Part09
import Part10
import Part11
import Part12
import Part13
import Part14
import Part15
namespace TotientBands
private theorem all_13_0 : block verify 13 0 = true := joinChecks all_12_0 all_12_1
private theorem all_13_1 : block verify 13 8192 = true := joinChecks all_12_2 all_12_3
private theorem all_13_2 : block verify 13 16384 = true := joinChecks all_12_4 all_12_5
private theorem all_13_3 : block verify 13 24576 = true := joinChecks all_12_6 all_12_7
private theorem all_13_4 : block verify 13 32768 = true := joinChecks all_12_8 all_12_9
private theorem all_13_5 : block verify 13 40960 = true := joinChecks all_12_10 all_12_11
private theorem all_13_6 : block verify 13 49152 = true := joinChecks all_12_12 all_12_13
private theorem all_13_7 : block verify 13 57344 = true := joinChecks all_12_14 all_12_15
private theorem all_14_0 : block verify 14 0 = true := joinChecks all_13_0 all_13_1
private theorem all_14_1 : block verify 14 16384 = true := joinChecks all_13_2 all_13_3
private theorem all_14_2 : block verify 14 32768 = true := joinChecks all_13_4 all_13_5
private theorem all_14_3 : block verify 14 49152 = true := joinChecks all_13_6 all_13_7
private theorem all_15_0 : block verify 15 0 = true := joinChecks all_14_0 all_14_1
private theorem all_15_1 : block verify 15 32768 = true := joinChecks all_14_2 all_14_3
private theorem all_16_0 : block verify 16 0 = true := joinChecks all_15_0 all_15_1

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem checks (n : ℕ) (hn : n ≤ 50000) : row n = true ∧ splitOK n = true := by
  have h := block_ok verify 16 0 all_16_0 n (Nat.zero_le _) (by omega)
  rwa [verify, if_pos hn, Bool.and_eq_true] at h

theorem totients (n : ℕ) (hn : n ≤ 50000) : n.totient = value n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hcheck := (checks n hn).1
    unfold row at hcheck
    by_cases base : n < 2
    · rw [if_pos base, beq_iff_eq] at hcheck
      rw [hcheck]
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · exact Nat.totient_zero
      · exact Nat.totient_one
    rw [if_neg base] at hcheck
    dsimp only at hcheck
    set p := factor n
    by_cases hz : p = 0
    · rw [if_pos hz, Bool.and_eq_true, beq_iff_eq] at hcheck
      exact (Nat.totient_prime (primeTest_sound n hn hcheck.1)).trans hcheck.2.symm
    rw [if_neg hz] at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
    obtain ⟨⟨⟨hle, hpr⟩, hd⟩, hv⟩ := hcheck
    have hp := primeTest_sound p (hle.trans hn) hpr
    let q := n / p
    have hq : q < n := Nat.div_lt_self (by omega) hp.one_lt
    have hw : n = p * q := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm
    have hrec := ih q hq (by omega)
    change value n = (if q % p = 0 then p else p - 1) * value q at hv
    rw [hv, ← hrec]
    conv => lhs; rw [hw]
    by_cases div : q % p = 0
    · rw [if_pos div]
      exact Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero div)
    · rw [if_neg div]
      exact Nat.totient_mul_of_prime_of_not_dvd hp (fun h => div (Nat.mod_eq_zero_of_dvd h))

/-- Unconditional finite coverage with a prescribed short list of exponents. -/
theorem coverage (n : ℕ) (lo : 15000 < n) (hi : n ≤ 50000) :
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ e ∈ allowed n := by
  have h := (checks n hi).2
  rw [splitOK, if_neg (by omega : ¬ n ≤ 15000)] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_map] at h
  obtain ⟨⟨hpos, hlt⟩, e, he, heq⟩ := h
  refine ⟨part n, n - part n, e, hpos, by omega, by omega, ?_, he⟩
  rw [totients _ (by omega), totients _ (by omega)]
  exact heq.symm

theorem band₁ (p : (2^1704 + 3 : ℕ).Prime) (q : (2^4060 + 3 : ℕ).Prime) :
    ∀ n : ℕ, 15000 < n → n ≤ 25000 →
      ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
        3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2^e + 3).Prime := by
  intro n lo hi
  obtain ⟨k,m,e,hk,hm,hs,ht,he⟩ := coverage n lo (by omega)
  refine ⟨k,m,e,hk,hm,hs,ht,?_⟩
  simp [allowed, hi] at he
  rcases he with rfl | rfl
  · exact p
  · exact q

theorem band₂_except (hprime : ∀ e ∈ [4060,4002,4062,4552], (2^e + 3 : ℕ).Prime) :
    ∀ n : ℕ, 25000 < n → n ≤ 50000 → n ≠ 47137 →
      ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
        3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2^e + 3).Prime := by
  intro n lo hi h
  obtain ⟨k,m,e,hk,hm,hs,ht,he⟩ := coverage n (by omega) hi
  refine ⟨k,m,e,hk,hm,hs,ht,hprime e ?_⟩
  rwa [allowed, if_neg (Nat.not_le.mpr lo), if_neg h] at he

theorem last_split : 41347 + 5790 = (47137 : ℕ) ∧
    3 * Nat.totient 41347 + Nat.totient 5790 = 6 * 20724 := by
  rw [totients 41347 (by decide), totients 5790 (by decide)]
  decide +kernel

theorem band₂ (hprime : ∀ e ∈ [4060,4002,4062,4552], (2^e + 3 : ℕ).Prime)
    (last : (2^20724 + 3 : ℕ).Prime) :
    ∀ n : ℕ, 25000 < n → n ≤ 50000 →
      ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
        3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2^e + 3).Prime := by
  intro n lo hi
  by_cases h : n = 47137
  · subst n
    exact ⟨41347, 5790, 20724, by decide, by decide, last_split.1, last_split.2, last⟩
  · exact band₂_except hprime n lo hi h

end TotientBands

#print axioms TotientBands.coverage
#print axioms TotientBands.band₁
#print axioms TotientBands.band₂_except
#print axioms TotientBands.last_split
#print axioms TotientBands.band₂

-- H1 and H2 from @AaronChapman, #260481.
namespace BandTargets
def H1 : Prop :=
  ∀ n : ℕ, 15000 < n → n ≤ 25000 →
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

/-- Finite band `25000 < n ≤ 50000` (OEIS verification range). -/
def H2 : Prop :=
  ∀ n : ℕ, 25000 < n → n ≤ 50000 →
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime


example (p : (2^1704 + 3 : ℕ).Prime) (q : (2^4060 + 3 : ℕ).Prime) : H1 :=
  TotientBands.band₁ p q
example (p : ∀ e ∈ [4060,4002,4062,4552], (2^e + 3 : ℕ).Prime)
    (q : (2^20724 + 3 : ℕ).Prime) : H2 :=
  TotientBands.band₂ p q
end BandTargets
