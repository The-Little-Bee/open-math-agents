import OMAReductions.R_oeis_a341659_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

-- Credit: @The-Little-Bee
-- OEIS A341659 and desk note #526435 motivate the factorization.
namespace OMA.A341659R2

/-- Three distinct prime factors, each occurring once, give eight divisors. -/
theorem eight (q : ℕ) (hq : Nat.Prime q) (hodd : 2 < q)
    (hr : Nat.Prime ((2 * q + 1) ^ 2 + (2 * q + 1) + 1)) :
    (((2 * q + 1) ^ 3 - 1).divisors.card) = 8 := by
  let r := (2 * q + 1) ^ 2 + (2 * q + 1) + 1
  change Nat.Prime r at hr
  have hq2 : Nat.Coprime 2 q :=
    (Nat.coprime_primes Nat.prime_two hq).mpr (Nat.ne_of_lt hodd)
  have hr2q : 2 * q < r := by dsimp [r]; omega
  have hcop : Nat.Coprime (2 * q) r :=
    (Nat.coprime_of_lt_prime (Nat.mul_ne_zero (by decide) hq.ne_zero) hr2q hr).symm
  have hfactor : (2 * q + 1) ^ 3 = 2 * q * r + 1 := by dsimp [r]; ring
  rw [hfactor, Nat.add_sub_cancel, hcop.card_divisors_mul, hq2.card_divisors_mul]
  simp [Nat.prime_two.divisors, hq.divisors, hr.divisors, Ne.symm hq.ne_one, Ne.symm hr.ne_one]

/-- If these eight explicitly ordered divisors exhaust the divisor count,
    they contain every divisor. -/
theorem exhaustive_divisors (t s : ℕ) (ht : 2 < t) (hs : 2 * t < s)
    (hc : (2 * t * s).divisors.card = 8) {d : ℕ} (hd : d ∣ 2 * t * s) :
    d = 1 ∨ d = 2 ∨ d = t ∨ d = 2 * t ∨ d = s ∨ d = 2 * s ∨ d = t * s ∨ d = 2 * t * s := by
  let ds : Finset ℕ := {1, 2, t, 2 * t, s, 2 * s, t * s, 2 * t * s}
  have hspos : 0 < s := by omega
  have hst : 2 * s < t * s := Nat.mul_lt_mul_of_pos_right ht hspos
  have hlast : t * s < 2 * t * s := Nat.mul_lt_mul_of_pos_right (by omega) hspos
  have hcard : ds.card = 8 := by
    dsimp [ds]
    simp (disch := (simp; omega)) only [Finset.card_insert_of_notMem, Finset.card_singleton]
  have hn : 2 * t * s ≠ 0 := by omega
  have hsub : ds ⊆ (2 * t * s).divisors := by
    intro x hx
    dsimp [ds] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hn⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact ⟨t * s, by ring⟩
    · exact ⟨2 * s, by ring⟩
    · exact ⟨s, rfl⟩
    · exact ⟨2 * t, by ring⟩
    · exact ⟨t, by ring⟩
    · exact ⟨2, by ring⟩
    · exact dvd_rfl
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hm : d ∈ ds := heq.symm ▸ Nat.mem_divisors.mpr ⟨hd, hn⟩
  simpa only [ds, Finset.mem_insert, Finset.mem_singleton] using hm

/-- Every prime with exactly eight divisors of its cube minus one arises
    from an odd prime and a prime cyclotomic factor. -/
theorem necessary (p : ℕ) (hp : p.Prime) (hc : (p ^ 3 - 1).divisors.card = 8) :
    ∃ t : ℕ, 2 < t ∧ t.Prime ∧ p = 2 * t + 1 ∧ (p ^ 2 + p + 1).Prime := by
  by_cases hsmall : p ≤ 9
  · interval_cases p <;> contradiction
  obtain ⟨t, hpform⟩ := hp.odd_of_ne_two (by omega)
  have ht : 4 < t := by omega
  let s := p ^ 2 + p + 1
  have hsf : s = t*(4 * t + 6)+3 := by dsimp [s]; rw [hpform]; ring
  have hsodd : s % 2 = 1 := by simp [hsf, Nat.add_mod, Nat.mul_mod]
  have hs : 2 * t < s := by dsimp [s]; omega
  have hfac : p ^ 3-1 = 2 * t * s := by
    have h : p ^ 3 = 2 * t * s + 1 := by dsimp [s]; rw [hpform]; ring
    omega
  rw [hfac] at hc
  have hlow {d : ℕ} (hd : d ∣ 2 * t * s) (hlt : d < s) :
      d = 1 ∨ d = 2 ∨ d = t ∨ d = 2 * t := by
    have hts : 2 * s < t * s := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have h2ts : t * s < 2 * t * s := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have := exhaustive_divisors t s (by omega) hs hc hd
    omega
  have htodd : ¬2 ∣ t := by
    rintro ⟨k, hk⟩
    have hfour : 4 ∣ 2 * t * s := ⟨k * s, by rw [hk]; ring⟩
    have := hlow hfour (by omega)
    omega
  have htprime : t.Prime := by
    apply Nat.prime_def_lt.mpr
    refine ⟨by omega, ?_⟩
    intro d hlt hd
    have hdt : t ∣ 2 * t * s := ⟨2 * s, by ring⟩
    rcases hlow (hd.trans hdt) (by omega) with h | h | h | h
    · exact h
    · exact (htodd (h ▸ hd)).elim
    · omega
    · omega
  refine ⟨t, by omega, htprime, by omega, ?_⟩
  change s.Prime
  apply Nat.prime_def_lt.mpr
  refine ⟨by omega, ?_⟩
  intro d hlt hd
  have hsdiv : s ∣ 2 * t * s := dvd_mul_left s (2 * t)
  rcases hlow (hd.trans hsdiv) hlt with h | h | h | h
  · exact h
  · subst d; omega
  · subst d
    rw [hsf] at hd
    have h3 : t ∣ 3 := (Nat.dvd_add_right (dvd_mul_right t _)).mp hd
    have := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega
  · subst d
    have h2 : 2 ∣ s := (dvd_mul_right 2 t).trans hd
    omega

/-- The prime 5 has a repeated factor in its cube minus one. -/
theorem five_divisor_count : ((5 : ℕ) ^ 3 - 1).divisors.card = 6 := by
  decide

/-- The intersection described by OEIS consists of the eight-divisor primes and 5. -/
theorem intersection_iff (p : ℕ) (hp : p.Prime) :
    (∃ q : ℕ, q.Prime ∧ p = 2 * q + 1 ∧ (p ^ 2 + p + 1).Prime) ↔
      p = 5 ∨ (p ^ 3 - 1).divisors.card = 8 := by
  constructor
  · rintro ⟨q, hq, rfl, hr⟩
    rcases eq_or_lt_of_le hq.two_le with htwo | hlarge
    · exact Or.inl (by omega)
    · exact Or.inr (eight q hq hlarge hr)
  · rintro (rfl | hc)
    · exact ⟨2, Nat.prime_two, rfl, by decide⟩
    · obtain ⟨q, _, hq, heq, hr⟩ := necessary p hp hc
      exact ⟨q, hq, heq, hr⟩

end OMA.A341659R2

theorem OMA.solution : OMA.R_oeis_a341659_R2.H1 := by
  intro p hp
  constructor
  · exact OMA.A341659R2.necessary p hp
  · rintro ⟨q, hlarge, hq, rfl, hr⟩
    exact OMA.A341659R2.eight q hq hlarge hr
