import Bands
import BasePrimes

/-!
The splitting lemmas come from Bands. The five primes below are closed
theorems, including the proofs of their small terminal primes.
-/
namespace CertifiedBands

open PrimeStep

set_option exponentiation.threshold 32768

theorem first : BandTargets.H1 :=
  TotientBands.band₁ prime_1704_from_1 prime_4060_from_1

theorem four : ∀ e ∈ [4060,4002,4062,4552], (2^e + 3 : ℕ).Prime := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact prime_4060_from_1
  · exact prime_4002_from_1
  · exact prime_4062_from_1
  · exact prime_4552_from_1

def splitAt (n : ℕ) : Prop :=
  ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
    3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

theorem exceptOne : ∀ n : ℕ, 25000 < n → n ≤ 50000 → n ≠ 47137 → splitAt n :=
  TotientBands.band₂_except four

theorem remaining : BandTargets.H2 ↔ splitAt 47137 := by
  constructor
  · exact fun h => h 47137 (by decide) (by decide)
  · intro h n lo hi
    by_cases hn : n = 47137
    · subst n
      exact h
    · exact exceptOne n lo hi hn

theorem ofLastPrime (h : (2^20724 + 3 : ℕ).Prime) : BandTargets.H2 :=
  TotientBands.band₂ four h

end CertifiedBands

#print axioms CertifiedBands.first
#print axioms CertifiedBands.four
#print axioms CertifiedBands.exceptOne
#print axioms CertifiedBands.remaining
#print axioms CertifiedBands.ofLastPrime
