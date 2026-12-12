import Bridge
import Mathlib.Tactic.NormNum.Prime
import Seg1704x1x82
import Seg4002x1x44
import Seg4002x45x109
import Seg4002x110x178
import Seg4060x1x44
import Seg4060x45x109
import Seg4060x110x175
import Seg4062x1x44
import Seg4062x45x108
import Seg4062x109x173
import Seg4552x1x39
import Seg4552x40x94
import Seg4552x95x144
import Seg4552x145x194
namespace PrimeStep
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 32768
private theorem base_1704 : Nat.Prime 12194971 :=
  @prime_of_check 12194971 46889 7 3796179 2801628 15 (by norm_num) (by decide +kernel)
theorem prime_1704_from_1 : Nat.Prime (2^1704 + 3 : ℕ) := by
  have h1 := part_1704_1_82 Nat.Prime (@prime_of_check) base_1704
  exact h1
#print axioms prime_1704_from_1
end PrimeStep
namespace PrimeStep
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 32768
private theorem base_4002 : Nat.Prime 134968549 :=
  @prime_of_check 134968549 26249 10 37791002 40674237 14 (by norm_num) (by decide +kernel)
theorem prime_4002_from_1 : Nat.Prime (2^4002 + 3 : ℕ) := by
  have h110 := part_4002_110_178 Nat.Prime (@prime_of_check) base_4002
  have h45 := part_4002_45_109 Nat.Prime (@prime_of_check) h110
  have h1 := part_4002_1_44 Nat.Prime (@prime_of_check) h45
  exact h1
#print axioms prime_4002_from_1
end PrimeStep
namespace PrimeStep
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 32768
private theorem base_4060 : Nat.Prime 4402037 :=
  @prime_of_check 4402037 29363 4 2044832 4341183 14 (by norm_num) (by decide +kernel)
theorem prime_4060_from_1 : Nat.Prime (2^4060 + 3 : ℕ) := by
  have h110 := part_4060_110_175 Nat.Prime (@prime_of_check) base_4060
  have h45 := part_4060_45_109 Nat.Prime (@prime_of_check) h110
  have h1 := part_4060_1_44 Nat.Prime (@prime_of_check) h45
  exact h1
#print axioms prime_4060_from_1
end PrimeStep
namespace PrimeStep
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 32768
private theorem base_4062 : Nat.Prime 5307481 :=
  @prime_of_check 5307481 25037 8 4522638 511921 14 (by norm_num) (by decide +kernel)
theorem prime_4062_from_1 : Nat.Prime (2^4062 + 3 : ℕ) := by
  have h109 := part_4062_109_173 Nat.Prime (@prime_of_check) base_4062
  have h45 := part_4062_45_108 Nat.Prime (@prime_of_check) h109
  have h1 := part_4062_1_44 Nat.Prime (@prime_of_check) h45
  exact h1
#print axioms prime_4062_from_1
end PrimeStep
namespace PrimeStep
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 32768
private theorem base_4552 : Nat.Prime 36355001 :=
  @prime_of_check 36355001 18749 6 12564078 13183162 14 (by norm_num) (by decide +kernel)
theorem prime_4552_from_1 : Nat.Prime (2^4552 + 3 : ℕ) := by
  have h145 := part_4552_145_194 Nat.Prime (@prime_of_check) base_4552
  have h95 := part_4552_95_144 Nat.Prime (@prime_of_check) h145
  have h40 := part_4552_40_94 Nat.Prime (@prime_of_check) h95
  have h1 := part_4552_1_39 Nat.Prime (@prime_of_check) h40
  exact h1
#print axioms prime_4552_from_1
end PrimeStep
