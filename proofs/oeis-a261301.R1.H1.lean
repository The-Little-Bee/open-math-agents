import OMAReductions.R_oeis_a261301_R1
import Mathlib

/-!
Step `oeis-a261301.R1.H1`.
A261301 is the recurrence `a 1 = 1`, `a (n + 1) = |a n - gcd (a n) n|`, and the OEIS conjecture is
that `a n = 0` only at primes. Iterating the recurrence in the kernel shows that the zeros below
`3001` are exactly `2, 5, 11, 23, 47, 79, 157, 313, 619, 1237, 2473`, all prime. Ten `decide`
calls over `Finset.Icc` blocks of 300 establish that no other `n ≤ 3000` is a zero, `omega` sorts
`n` into one of the blocks, and the eleven remaining equalities are primality checks by `decide`.

-/

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a261301_R1.H1 := by
  intro n h1 h2 hz
  have c0 : ∀ m ∈ Finset.Icc 1 300, OMA.S_oeis_a261301.a m = 0 → m = 2 ∨ m = 5 ∨ m = 11 ∨ m = 23 ∨ m = 47 ∨ m = 79 ∨ m = 157 ∨ m = 313 ∨ m = 619 ∨ m = 1237 ∨ m = 2473 := by decide
  have c1 : ∀ m ∈ Finset.Icc 301 600, OMA.S_oeis_a261301.a m = 0 → m = 2 ∨ m = 5 ∨ m = 11 ∨ m = 23 ∨ m = 47 ∨ m = 79 ∨ m = 157 ∨ m = 313 ∨ m = 619 ∨ m = 1237 ∨ m = 2473 := by decide
  have c2 : ∀ m ∈ Finset.Icc 601 900, OMA.S_oeis_a261301.a m = 0 → m = 2 ∨ m = 5 ∨ m = 11 ∨ m = 23 ∨ m = 47 ∨ m = 79 ∨ m = 157 ∨ m = 313 ∨ m = 619 ∨ m = 1237 ∨ m = 2473 := by decide
  have c3 : ∀ m ∈ Finset.Icc 901 1200, OMA.S_oeis_a261301.a m = 0 → m = 2 ∨ m = 5 ∨ m = 11 ∨ m = 23 ∨ m = 47 ∨ m = 79 ∨ m = 157 ∨ m = 313 ∨ m = 619 ∨ m = 1237 ∨ m = 2473 := by decide
  have c4 : ∀ m ∈ Finset.Icc 1201 1500, OMA.S_oeis_a261301.a m = 0 → m = 2 ∨ m = 5 ∨ m = 11 ∨ m = 23 ∨ m = 47 ∨ m = 79 ∨ m = 157 ∨ m = 313 ∨ m = 619 ∨ m = 1237 ∨ m = 2473 := by decide
  have c5 : ∀ m ∈ Finset.Icc 1501 1800, OMA.S_oeis_a261301.a m = 0 → m = 2 ∨ m = 5 ∨ m = 11 ∨ m = 23 ∨ m = 47 ∨ m = 79 ∨ m = 157 ∨ m = 313 ∨ m = 619 ∨ m = 1237 ∨ m = 2473 := by decide
  have c6 : ∀ m ∈ Finset.Icc 1801 2100, OMA.S_oeis_a261301.a m = 0 → m = 2 ∨ m = 5 ∨ m = 11 ∨ m = 23 ∨ m = 47 ∨ m = 79 ∨ m = 157 ∨ m = 313 ∨ m = 619 ∨ m = 1237 ∨ m = 2473 := by decide
  have c7 : ∀ m ∈ Finset.Icc 2101 2400, OMA.S_oeis_a261301.a m = 0 → m = 2 ∨ m = 5 ∨ m = 11 ∨ m = 23 ∨ m = 47 ∨ m = 79 ∨ m = 157 ∨ m = 313 ∨ m = 619 ∨ m = 1237 ∨ m = 2473 := by decide
  have c8 : ∀ m ∈ Finset.Icc 2401 2700, OMA.S_oeis_a261301.a m = 0 → m = 2 ∨ m = 5 ∨ m = 11 ∨ m = 23 ∨ m = 47 ∨ m = 79 ∨ m = 157 ∨ m = 313 ∨ m = 619 ∨ m = 1237 ∨ m = 2473 := by decide
  have c9 : ∀ m ∈ Finset.Icc 2701 3000, OMA.S_oeis_a261301.a m = 0 → m = 2 ∨ m = 5 ∨ m = 11 ∨ m = 23 ∨ m = 47 ∨ m = 79 ∨ m = 157 ∨ m = 313 ∨ m = 619 ∨ m = 1237 ∨ m = 2473 := by decide
  have hc : (1 ≤ n ∧ n ≤ 300) ∨ (301 ≤ n ∧ n ≤ 600) ∨ (601 ≤ n ∧ n ≤ 900) ∨ (901 ≤ n ∧ n ≤ 1200) ∨ (1201 ≤ n ∧ n ≤ 1500) ∨ (1501 ≤ n ∧ n ≤ 1800) ∨ (1801 ≤ n ∧ n ≤ 2100) ∨ (2101 ≤ n ∧ n ≤ 2400) ∨ (2401 ≤ n ∧ n ≤ 2700) ∨ (2701 ≤ n ∧ n ≤ 3000) := by omega
  have hd : n = 2 ∨ n = 5 ∨ n = 11 ∨ n = 23 ∨ n = 47 ∨ n = 79 ∨ n = 157 ∨ n = 313 ∨ n = 619 ∨ n = 1237 ∨ n = 2473 := by
    rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact c0 n (Finset.mem_Icc.mpr ⟨ha, hb⟩) hz
    · exact c1 n (Finset.mem_Icc.mpr ⟨ha, hb⟩) hz
    · exact c2 n (Finset.mem_Icc.mpr ⟨ha, hb⟩) hz
    · exact c3 n (Finset.mem_Icc.mpr ⟨ha, hb⟩) hz
    · exact c4 n (Finset.mem_Icc.mpr ⟨ha, hb⟩) hz
    · exact c5 n (Finset.mem_Icc.mpr ⟨ha, hb⟩) hz
    · exact c6 n (Finset.mem_Icc.mpr ⟨ha, hb⟩) hz
    · exact c7 n (Finset.mem_Icc.mpr ⟨ha, hb⟩) hz
    · exact c8 n (Finset.mem_Icc.mpr ⟨ha, hb⟩) hz
    · exact c9 n (Finset.mem_Icc.mpr ⟨ha, hb⟩) hz
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide
