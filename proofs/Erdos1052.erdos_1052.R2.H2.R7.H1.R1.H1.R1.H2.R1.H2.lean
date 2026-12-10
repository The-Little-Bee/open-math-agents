import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Choose

-- Credit: @The-Little-Bee, using Codex.
-- Step H2 of the successor-factor reduction by @bennybuoy.

open Finset

/-- Match chosen odd primes to distinct members of S. Each unmatched index
uses up one prime factor of c, counted with multiplicity. The induction
allows indices outside S, since a used prime must be removed from S. -/
private theorem match_odd_factors (f : ℕ → ℕ) (b c : ℕ) (S R : Finset ℕ)
    (hc : c ≠ 0) (hs : ∀ q ∈ S, q.Prime)
    (hf : ∀ p ∈ R, (f p).Prime ∧ f p ≠ 2)
    (hd : (∏ p ∈ R, f p) ∣ (2 ^ b * c) * ∏ q ∈ S, q) :
    ∃ T ⊆ R, Set.InjOn f (T : Set ℕ) ∧ (∀ p ∈ T, f p ∈ S) ∧
      R.card ≤ c.primeFactorsList.length + T.card := by
  induction R using Finset.induction_on generalizing c S with
  | empty => exact ⟨∅, by simp⟩
  | @insert p R hp ih =>
    obtain ⟨prime, odd⟩ := hf p (mem_insert_self p R)
    have rest (x) (hx : x ∈ R) := hf x (mem_insert_of_mem hx)
    rw [prod_insert hp] at hd
    by_cases hcore : f p ∣ c
    · obtain ⟨d, rfl⟩ := hcore
      have hd0 : d ≠ 0 := right_ne_zero_of_mul hc
      have div : (∏ x ∈ R, f x) ∣ (2 ^ b * d) * ∏ q ∈ S, q := by
        apply (Nat.mul_dvd_mul_iff_left prime.pos).mp
        rwa [show f p * (2 ^ b * d * ∏ q ∈ S, q) =
          2 ^ b * (f p * d) * ∏ q ∈ S, q by ac_rfl]
      obtain ⟨T, sub, inj, mem, bound⟩ := ih d S hd0 hs rest div
      refine ⟨T, sub.trans (subset_insert _ _), inj, mem, ?_⟩
      rw [card_insert_of_notMem hp, (Nat.perm_primeFactorsList_mul prime.ne_zero hd0).length_eq,
        List.length_append, Nat.primeFactorsList_prime prime, List.length_singleton]
      omega
    · have hdq := (dvd_mul_right (f p) (∏ x ∈ R, f x)).trans hd
      have hpow : ¬ f p ∣ 2 ^ b := fun h =>
        odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow h))
      have hprod := (prime.dvd_mul.mp hdq).resolve_left
        (fun h => (prime.dvd_mul.mp h).elim hpow hcore)
      obtain ⟨q, hq, hdiv⟩ := (prime.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
      have hmem : f p ∈ S := ((Nat.prime_dvd_prime_iff_eq prime (hs q hq)).mp hdiv).symm ▸ hq
      have div : (∏ x ∈ R, f x) ∣ (2 ^ b * c) * ∏ q ∈ S.erase (f p), q := by
        apply (Nat.mul_dvd_mul_iff_left prime.pos).mp
        rw [mul_left_comm, Finset.mul_prod_erase S (fun q => q) hmem]
        exact hd
      obtain ⟨T, sub, inj, mem, bound⟩ := ih c (S.erase (f p)) hc
        (fun q hq => hs q (mem_erase.mp hq).2) rest div
      have fresh : p ∉ T := fun h => hp (sub h)
      refine ⟨insert p T, insert_subset_insert p sub, ?_, ?_, ?_⟩
      · rw [coe_insert]
        apply (Set.injOn_insert (s := (T : Set ℕ)) (a := p) fresh).mpr
        refine ⟨inj, ?_⟩
        rintro ⟨x, hx, heq⟩
        exact (mem_erase.mp (mem x hx)).1 heq
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hmem
        · exact (mem_erase.mp (mem x hx)).2
      · rw [card_insert_of_notMem hp, card_insert_of_notMem fresh]
        omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R1.H2 := by
  intro c b S R hc _ hs hd available
  choose! f hf hodd using available
  have divides : (∏ p ∈ R, f p) ∣ ∏ p ∈ R, (p + 1) :=
    prod_dvd_prod_of_dvd _ _ (fun p hp => Nat.dvd_of_mem_primeFactors (hf p hp))
  obtain ⟨T, sub, inj, mem, bound⟩ := match_odd_factors f b c S R hc hs
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (hf p hp), hodd p hp⟩) (divides.trans hd)
  exact ⟨T, sub, f, inj, fun p hp => ⟨mem p hp,
    Nat.dvd_of_mem_primeFactors (hf p (sub hp)), hodd p (sub hp)⟩, bound⟩
