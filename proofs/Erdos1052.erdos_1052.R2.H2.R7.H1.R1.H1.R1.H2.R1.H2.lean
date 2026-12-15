import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Choose

-- Credit: @The-Little-Bee. Step H2 of #106567.
-- Choose all factors before induction. Each cancellation either spends
-- one prime factor of c or makes one value unavailable for the next step.
open Finset

private theorem matchFactors (f : ℕ → ℕ) (b c : ℕ) (S R : Finset ℕ)
    (h : c ≠ 0) (s : ∀ q ∈ S, q.Prime)
    (a : ∀ p ∈ R, (f p).Prime ∧ f p ≠ 2)
    (d : (∏ p ∈ R, f p) ∣ 2^b*c*∏ q ∈ S, q) :
    ∃ T ⊆ R, Set.InjOn f T ∧ (∀ p ∈ T, f p ∈ S) ∧
      R.card ≤ c.primeFactorsList.length + T.card := by
  induction R using Finset.induction_on generalizing c S with
  | empty => exact ⟨∅, by simp⟩
  | @insert p R hp ih =>
    obtain ⟨prime, oddFactor⟩ := a p (mem_insert_self ..)
    have r x (hx : x ∈ R) := a x (mem_insert_of_mem hx)
    rw [prod_insert hp] at d
    rw [card_insert_of_notMem hp]
    -- A factor paid by the core reduces its length by exactly one.
    by_cases k : f p ∣ c
    · obtain ⟨t, rfl⟩ := k
      have ht := right_ne_zero_of_mul h
      obtain ⟨T, i, j, l, w⟩ := ih t S ht s r (by
        apply (Nat.mul_dvd_mul_iff_left prime.pos).mp
        simpa only [mul_assoc, mul_left_comm, mul_comm] using d)
      refine ⟨T, i.trans (subset_insert ..), j, l, ?_⟩
      have e := (Nat.perm_primeFactorsList_mul prime.ne_zero ht).length_eq
      simp [Nat.primeFactorsList_prime prime] at e
      omega
    -- Otherwise the product over S must contain this prime itself.
    · have g := (dvd_mul_right _ _).trans d
      have z := (prime.dvd_mul.mp g).resolve_left fun y =>
        oddFactor ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
          (prime.dvd_of_dvd_pow ((prime.dvd_mul.mp y).resolve_right k)))
      obtain ⟨q, hq, e⟩ := (prime.prime.dvd_finsetProd_iff id).mp z
      have m : f p ∈ S := ((Nat.prime_dvd_prime_iff_eq prime (s q hq)).mp e).symm ▸ hq
      obtain ⟨T, i, j, l, w⟩ := ih c (S.erase (f p)) h
        (fun q x => s q (mem_of_mem_erase x)) r (by
          apply (Nat.mul_dvd_mul_iff_left prime.pos).mp
          rwa [mul_left_comm, mul_prod_erase S (fun q => q) m])
      -- All remaining matched values lie in the erased set.
      have t : p ∉ T := fun x => hp (i x)
      refine ⟨insert p T, insert_subset_insert p i, ?_, ?_, ?_⟩
      · rw [coe_insert, Set.injOn_insert t]
        exact ⟨j, fun ⟨x, hx, e⟩ => (mem_erase.mp (l x hx)).1 e⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact m
        · exact mem_of_mem_erase (l x hx)
      · rw [card_insert_of_notMem t]
        omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R1.H2 := by
  intro c b S R h _ s d a
  choose! f g o using a
  have divides p (x : p ∈ R) := Nat.dvd_of_mem_primeFactors (g p x)
  obtain ⟨T, i, j, l, w⟩ := matchFactors f b c S R h s
    (fun p x => ⟨Nat.prime_of_mem_primeFactors (g p x), o p x⟩)
    ((prod_dvd_prod_of_dvd _ _ divides).trans d)
  exact ⟨T, i, f, j, fun p x => ⟨l p x, divides p (i x), o p (i x)⟩, w⟩
