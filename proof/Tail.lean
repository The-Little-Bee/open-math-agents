import TailPart0
import TailPart1
import TailPart2
import TailPart3
namespace TailData
private theorem ext_13_0 : TotientBands.block verify 13 50001 = true := TotientBands.joinChecks ext_12_0 ext_12_1
private theorem ext_13_1 : TotientBands.block verify 13 58193 = true := TotientBands.joinChecks ext_12_2 ext_12_3
private theorem ext_14_0 : TotientBands.block verify 14 50001 = true := TotientBands.joinChecks ext_13_0 ext_13_1

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem checks (n : ℕ) (lo : 50000 < n) (hi : n ≤ 66328) :
    (n ≤ 65535 → row n = true) ∧ splitOK n = true := by
  have h := TotientBands.block_ok verify 14 50001 ext_14_0 n (by omega) (by omega)
  rw [verify, if_pos hi, Bool.and_eq_true] at h
  exact ⟨fun hn => by simpa only [if_pos hn] using h.1, h.2⟩

theorem totients (n : ℕ) (hn : n ≤ 65535) : n.totient = value n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases initial : n ≤ 50000
    · rw [value, if_pos initial, TotientBands.totients n initial]
    have hcheck := (checks n (by omega) (by omega)).1 hn
    unfold row at hcheck
    have base : ¬ n < 2 := by omega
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



theorem coverage (n : ℕ) (lo : 50000 < n) (hi : n ≤ 66328) :
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ e ∈ exps := by
  have h := (checks n lo hi).2
  simp only [splitOK, Bool.and_eq_true, decide_eq_true_eq, List.mem_map] at h
  obtain ⟨⟨hpos, hlt, hk, hm⟩, e, he, heq⟩ := h
  refine ⟨part n, n - part n, e, hpos, by omega, by omega, ?_, he⟩
  rw [totients _ hk, totients _ hm]
  exact heq.symm

def H3 : Prop :=
  ∀ n : ℕ, 50000 < n →
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime



def rest : Prop :=
  ∀ n : ℕ, 66328 < n →
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

theorem remaining (prime : ∀ e ∈ exps, (2^e + 3 : ℕ).Prime) : H3 ↔ rest := by
  constructor
  · exact fun h n hn => h n (by omega)
  · intro h n hn
    by_cases a : n ≤ 66328
    · obtain ⟨k,m,e,hk,hm,hs,ht,he⟩ := coverage n hn a
      exact ⟨k,m,e,hk,hm,hs,ht,prime e he⟩
    · exact h n (by omega)

end TailData

#print axioms TailData.coverage
#print axioms TailData.remaining
