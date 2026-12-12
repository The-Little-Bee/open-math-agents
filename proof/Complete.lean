import FiniteBands
import LastPrime

-- This file requires the complete 781-step chain, including the last prime leaf.
namespace CertifiedBands

theorem second : BandTargets.H2 :=
  ofLastPrime PrimeStep.prime_20724_from_1

theorem verifiedRange (n : ℕ) (lo : 15000 < n) (hi : n ≤ 50000) : splitAt n := by
  by_cases h : n ≤ 25000
  · exact first n lo h
  · exact second n (Nat.lt_of_not_le h) hi

end CertifiedBands

#print axioms CertifiedBands.second
#print axioms CertifiedBands.verifiedRange
