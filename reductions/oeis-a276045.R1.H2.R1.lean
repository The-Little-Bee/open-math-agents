import OMAReductions.R_oeis_a276045_R1
import Mathlib.Order.Interval.Finset.Basic

-- Credit: @The-Little-Bee. The parent reduction is by @ellisjr.
namespace OMA.R_oeis_a276045_R1_H2_R1

/-- For large twin primes 6k-1 and 6k+1, the two divisor conditions
are exactly primality of 4k+1 and a distinct-prime factorization of 12k-1. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (6*k-1).Prime → (6*k+1).Prime →
    (((12*k-1).divisors.card = 4 ∧ (12*k+3).divisors.card = 4) ↔
      ((4*k+1).Prime ∧ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ 12*k-1 = a*b))

/-- The remaining unbounded prime pattern, without divisor counts.
The two factors a and b may both vary with k. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ k a b : ℕ, B < k ∧ (6*k-1).Prime ∧ (6*k+1).Prime ∧
    (4*k+1).Prime ∧ a.Prime ∧ b.Prime ∧ a ≠ b ∧ 12*k-1 = a*b

theorem main : H1 → H2 → OMA.R_oeis_a276045_R1.H2 := by
  intro characterize unbounded
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨k,a,b,hk,hp,hq,ht,ha,hb,ne,prod⟩ := unbounded (B+2)
  obtain ⟨left,right⟩ := (characterize k (by omega) hp hq).mpr ⟨ht,a,b,ha,hb,ne,prod⟩
  refine ⟨6*k-1, ⟨hp, ?_, ?_, ?_⟩, by omega⟩
  · rwa [show 6*k-1+2 = 6*k+1 by omega]
  · rwa [show 2*(6*k-1)+1 = 12*k-1 by omega]
  · rwa [show 2*(6*k-1)+5 = 12*k+3 by omega]

/-- No infinite subfamily is discarded by the change of variables. -/
theorem necessary (characterize : H1) (twins : OMA.R_oeis_a276045_R1.H2) : H2 := by
  intro B
  obtain ⟨p, ⟨hp,hq,left,right⟩, big⟩ := Set.Infinite.exists_gt twins (6*B+17)
  have odd := hp.odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at odd
  have np : ¬3 ∣ p := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have nq : ¬3 ∣ p+2 := fun h => ((Nat.dvd_prime hq).mp h).elim (by omega) (by omega)
  have residue : p % 6 = 5 := by
    have h2 : p % 6 % 2 = p % 2 := Nat.mod_mul_right_mod p 2 3
    have h3 : p % 6 % 3 = p % 3 := Nat.mod_mul_right_mod p 3 2
    have n0 : p % 3 ≠ 0 := fun h => np (Nat.dvd_of_mod_eq_zero h)
    have n1 : p % 3 ≠ 1 := by
      intro h
      apply nq
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, h]
    omega
  let k := (p+1)/6
  have eq : 6*k = p+1 := by dsimp [k]; omega
  have hp' : (6*k-1).Prime := by rwa [show 6*k-1 = p by omega]
  have hq' : (6*k+1).Prime := by rwa [show 6*k+1 = p+2 by omega]
  rw [show 2*p+1 = 12*k-1 by omega] at left
  rw [show 2*p+5 = 12*k+3 by omega] at right
  obtain ⟨ht,a,b,ha,hb,ne,prod⟩ := (characterize k (by omega) hp' hq').mp ⟨left,right⟩
  exact ⟨k,a,b,by omega,hp',hq',ht,ha,hb,ne,prod⟩

/-- The twin-prime set is contained in the parent reduction's first set. -/
theorem all_claims (twins : OMA.R_oeis_a276045_R1.H2) :
    type_of% @OMA.S_oeis_a276045.main := by
  apply OMA.R_oeis_a276045_R1.main _ twins
  apply Set.Infinite.mono _ twins
  exact fun _ h => ⟨h.1,h.2.2.1⟩

/-- In particular the remaining prime pattern is equivalent to the
entire original conjunction once the elementary characterization is proved. -/
theorem original_iff (characterize : H1) : (type_of% @OMA.S_oeis_a276045.main) ↔ H2 := by
  constructor
  · rintro ⟨_,_,twins⟩
    apply necessary characterize
    apply Set.Infinite.mono _ twins
    rintro p ⟨⟨hp,h⟩,hq,h'⟩
    refine ⟨hp,hq,(OMA.R_oeis_a276045_R1.memS hp).mp h,?_⟩
    rw [← show 2*(p+2)+1 = 2*p+5 by omega]
    exact (OMA.R_oeis_a276045_R1.memS hq).mp h'
  · exact fun h => all_claims (main characterize h)

end OMA.R_oeis_a276045_R1_H2_R1

namespace OMA.R_oeis_a276045_R1_H2_R1

/-- The four linear forms proposed by @para1lel in Left to Solve note
#1898510 have coprime products at zero and three. -/
theorem tuple_admissible : ∀ q : ℕ, q.Prime →
    ∃ k : ℕ, ¬q ∣ (30*k+17)*(30*k+19)*(12*k+7)*(20*k+13) := by
  intro q hq
  let f (k : ℕ) := (30*k+17)*(30*k+19)*(12*k+7)*(20*k+13)
  by_cases h : q ∣ f 0
  · refine ⟨3, fun h' => ?_⟩
    have g : Nat.gcd (f 0) (f 3) = 1 := by decide
    have d := Nat.dvd_gcd h (show q ∣ f 3 from h')
    rw [g] at d
    exact hq.ne_one (Nat.dvd_one.mp d)
  · exact ⟨0, h⟩

/-- Dickson's conjecture for just these four forms suffices for the twin-pair
claim. The infinitude of simultaneous prime values is an assumption. -/
theorem tuple_suffices :
    ((∀ q : ℕ, q.Prime → ∃ k, ¬q ∣ ((30*k+17)*(30*k+19)*(12*k+7)*(20*k+13))) →
      ∀ B : ℕ, ∃ k, B < k ∧ (30 * k + 17).Prime ∧ (30 * k + 19).Prime ∧
        (12 * k + 7).Prime ∧ (20 * k + 13).Prime) → OMA.R_oeis_a276045_R1.H2 := by
  intro dickson
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨k, hk, hp, ht, ha, hb⟩ := dickson tuple_admissible B
  refine ⟨30 * k + 17, ⟨hp, ht, ?_, ?_⟩, by omega⟩
  · exact (OMA.R_oeis_a276045_R1.bwd hp ha (by omega)).1
  · have h3 : Nat.Prime 3 := by decide
    have cop := (Nat.coprime_primes h3 hb).mpr (by omega)
    rw [show 2 * (30 * k + 17) + 5 = 3 * (20 * k + 13) by omega,
      Nat.Coprime.card_divisors_mul cop,
      OMA.R_oeis_a276045_R1.card_div_prime h3,
      OMA.R_oeis_a276045_R1.card_div_prime hb]

end OMA.R_oeis_a276045_R1_H2_R1
