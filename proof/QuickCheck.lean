import Bridge
import Mathlib.Tactic.NormNum.Prime
import Sanity

/-!
A small self-contained instance of the same rule used in the long chains.
The first proof uses trial division on 25037. Both larger candidates are
then certified by the point-order criterion. No order supplied by a database
is assumed.
-/
namespace A234451

open PrimeStep

theorem examplePrime : Nat.Prime 5307481 :=
  @prime_of_check 5307481 25037 8 4522638 511921 14
    (by norm_num) (by decide +kernel)

theorem twoSteps : Nat.Prime 106977948157 :=
  @prime_of_check 106977948157 5307481 1 52063640217 24365081207 22
    examplePrime (by decide +kernel)

end A234451

#print axioms A234451.twoSteps
