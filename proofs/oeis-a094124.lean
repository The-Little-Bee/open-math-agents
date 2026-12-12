import OMAStatements.S_oeis_a094124

/-!
For A094124, the factorial gap in the first proof (PR #67005) can be
placed among the prime values themselves. Select the first prime-indexed
prime above the gap. Subtracting an odd prime q gives an even shift,
and every earlier difference is already nonpositive. Taking longer
gaps makes the shifts realizing each q unbounded.
-/

open OMA.S_oeis_a094124

private theorem unbounded_shifts (q L : ℕ) (hq : q.Prime) (ho : Odd q) :
    ∃ n > L, isFirstPrimeForEven n q := by
  let b := (L + q + 2).factorial
  have hb : 0 < b := Nat.factorial_pos _
  have ex : ∃ r, r.Prime ∧ b + 2 ≤ nthPrime r := by
    obtain ⟨r, hr, hp⟩ := Nat.exists_infinite_primes (b + 3)
    have lower : r - 1 ≤ nthPrime r := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _
    exact ⟨r, hp, by omega⟩
  let p := Nat.find ex
  obtain ⟨hp, hx⟩ : p.Prime ∧ b + 2 ≤ nthPrime p := Nat.find_spec ex
  have prime : (nthPrime p).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have gap : b + (L + q + 2) < nthPrime p := by
    by_contra! h
    let d := nthPrime p - b
    have hd : 2 ≤ d := by dsimp [d]; omega
    have hs : b + d = nthPrime p := by dsimp [d]; omega
    have div : d ∣ b := Nat.dvd_factorial (by omega) (by dsimp [d]; omega)
    have := prime.eq_one_or_self_of_dvd d (hs ▸ dvd_add div (dvd_refl d))
    omega
  have odd := prime.odd_of_ne_two (by omega)
  have pos := hq.pos
  refine ⟨nthPrime p - q, by omega, ?_, p, hp, by omega, by omega, hq, ?_⟩
  · obtain ⟨a, ha⟩ := odd
    obtain ⟨c, hc⟩ := ho
    exact ⟨a - c, by omega⟩
  · intro r hr hrp h
    exact Nat.find_min ex hrp ⟨hr, by have := h.1; omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a094124.main := by
  intro q hq ho
  obtain ⟨n, _, hn⟩ := unbounded_shifts q 0 hq ho
  exact ⟨n, hn⟩
