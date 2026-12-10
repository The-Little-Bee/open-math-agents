import OMAReductions.R_mse_1148543_R3
import Mathlib.Data.Nat.Prime.Factorial

-- Credit: @The-Little-Bee with Codex. Finite step H2 of @MBimrose's R3.
-- Source: https://math.stackexchange.com/questions/1148543

namespace TwinMiddle

-- In this range, every composite number has a prime divisor at most 500.
-- A single gcd with 500! therefore suffices for each primality test.
private def good (n : ℕ) : Bool :=
  Nat.ble 501 n && Nat.ble n 250000 && Nat.beq (Nat.gcd n (Nat.factorial 500)) 1

private theorem good_prime {n : ℕ} (h : good n = true) : n.Prime := by
  simp only [good, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨lo, hi⟩, cop⟩ := h
  have hmf : 500 < n.minFac := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp cop
  by_contra hn
  have upper := Nat.minFac_sq_le_self (by omega : 0 < n) hn
  have lower : 501^2 ≤ n.minFac^2 := Nat.pow_le_pow_left hmf 2
  omega

private theorem prime_good {n : ℕ} (hp : n.Prime) (lo : 500 < n) (hi : n ≤ 250000) :
    good n = true := by
  simp only [good, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  exact ⟨⟨lo, hi⟩, hp.coprime_factorial_of_lt lo⟩

-- A greedy search suggested these nine possible smaller summands.
-- For each surviving p, the kernel checks both primes of a matching pair.
private def choices : List ℕ := [3313,4457,2693,2917,3617,3373,2203,887,503]

private def pair (p q : ℕ) : Bool :=
  Nat.ble (q+1) p && good q && good (p+(p+2)-q)

private def row (p : ℕ) : Bool :=
  !(good p) || !(good (p+2)) || choices.any (pair p)

private theorem row_sound {p : ℕ} (h : row p = true) (hp : good p = true)
    (hp2 : good (p+2) = true) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q+r = p+(p+2) ∧ q ≠ p := by
  have hit : choices.any (pair p) = true := by simpa [row, hp, hp2] using h
  obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hit
  simp only [pair, Bool.and_eq_true, Nat.ble_eq] at hq
  obtain ⟨⟨lt, a⟩, b⟩ := hq
  exact ⟨q, _, good_prime a, good_prime b, by omega, by omega, by omega⟩

-- A node of depth k covers 2^k consecutive indices of p = 6i + 5.
-- Branching keeps the kernel recursion shallow. Ignore padding at the end.
private def block : ℕ → ℕ → Bool
  | 0, i => if Nat.ble 20000 i then true else row (6*i+5)
  | k+1, i => block k i && block k (i+2^k)

private theorem block_sound (k i j : ℕ) (hb : block k i = true)
    (lo : i ≤ j) (hi : j < i+2^k) (stop : j < 20000) : row (6*j+5) = true := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero] at hi
    have eq : j = i := by omega
    subst j
    simpa [block, Nat.ble_eq, Nat.not_le_of_gt stop] using hb
  | succ k ih =>
    rw [block, Bool.and_eq_true] at hb
    rw [pow_succ] at hi
    by_cases lt : j < i+2^k
    · exact ih i hb.1 lo lt
    · exact ih _ hb.2 (by omega) (by omega)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2048 in
private theorem checked : block 15 1666 = true := by decide +kernel

private theorem large_prime_residues (p : ℕ) (hp : p.Prime) (lo : 5 < p) :
    p % 2 ≠ 0 ∧ p % 3 ≠ 0 := by
  constructor
  · intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  · intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega

theorem middle (p : ℕ) (hp : p.Prime) (hp2 : (p+2).Prime)
    (lo : 10000 ≤ p) (hi : p < 120000) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q+r = p+(p+2) ∧ q ≠ p := by
  obtain ⟨h2, h3⟩ := large_prime_residues p hp (by omega)
  have h3' := (large_prime_residues _ hp2 (by omega)).2
  have table : ∀ t : Fin 6, t.val % 2 ≠ 0 → t.val % 3 ≠ 0 →
      (t.val+2) % 3 ≠ 0 → t.val = 5 := by decide
  have rem : p % 6 = 5 := by
    apply table ⟨p % 6, Nat.mod_lt _ (by decide)⟩
    · exact (Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)).trans_ne h2
    · exact (Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)).trans_ne h3
    · change (p % 6 + 2) % 3 ≠ 0
      rw [Nat.add_mod, Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6), ← Nat.add_mod]
      exact h3'
  have eq : 6*(p/6)+5 = p := by omega
  have h := block_sound 15 1666 (p/6) checked (by omega) (by omega) (by omega)
  rw [eq] at h
  exact row_sound h (prime_good hp (by omega) (by omega))
    (prime_good hp2 (by omega) (by omega))

end TwinMiddle

theorem OMA.solution : OMA.R_mse_1148543_R3.H2 := by
  intro p hp hp2 _ lo hi
  exact TwinMiddle.middle p hp hp2 lo hi
