import OMAStatements.S_oeis_a271480
import Mathlib

namespace OMA.P_oeis_a271480

def N (n : ℕ) : ℤ := 93 + 3 * (-1) ^ n + 88 * (n : ℤ) + 4 * (n : ℤ) ^ 2 + 8 * (n : ℤ) ^ 3 + 2 * (n : ℤ) ^ 4

theorem zcheck : ∀ x : ZMod 96, (93 + 3 * (if x.val % 2 = 0 then 1 else -1) + 88 * x + 4 * x ^ 2
    + 8 * x ^ 3 + 2 * x ^ 4 : ZMod 96) = 0 := by decide

theorem dvdN (n : ℕ) : (96 : ℤ) ∣ N n := by
  have h := zcheck (n : ZMod 96)
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd n (by norm_num : 2 ∣ 96)] at h
  have hp : ((-1 : ZMod 96)) ^ n = if n % 2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow, if_pos (Nat.even_iff.mp he)]
    · rw [ho.neg_one_pow, if_neg (by rw [Nat.odd_iff] at ho; omega)]
  rw [← hp] at h
  have : ((N n : ℤ) : ZMod 96) = 0 := by
    simp only [N]; push_cast; exact h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 96).mp this

theorem haN (n : ℕ) : 96 * OMA.S_oeis_a271480.a n = N n := by
  simp only [OMA.S_oeis_a271480.a]
  exact Int.mul_ediv_cancel' (dvdN n)

end OMA.P_oeis_a271480

open PowerSeries OMA.P_oeis_a271480 in
theorem OMA.solution : type_of% @OMA.S_oeis_a271480.main := by
  have hrec : ∀ m : ℕ, OMA.S_oeis_a271480.a (m + 6) = 4 * OMA.S_oeis_a271480.a (m + 5) -
      5 * OMA.S_oeis_a271480.a (m + 4) + 5 * OMA.S_oeis_a271480.a (m + 2) -
      4 * OMA.S_oeis_a271480.a (m + 1) + OMA.S_oeis_a271480.a m := by
    intro m
    have h0 := haN m
    have h1 := haN (m + 1)
    have h2 := haN (m + 2)
    have h4 := haN (m + 4)
    have h5 := haN (m + 5)
    have h6 := haN (m + 6)
    simp only [N] at h0 h1 h2 h4 h5 h6
    push_cast at h0 h1 h2 h4 h5 h6
    have : (96 : ℤ) * OMA.S_oeis_a271480.a (m + 6) = 96 * (4 * OMA.S_oeis_a271480.a (m + 5) -
      5 * OMA.S_oeis_a271480.a (m + 4) + 5 * OMA.S_oeis_a271480.a (m + 2) -
      4 * OMA.S_oeis_a271480.a (m + 1) + OMA.S_oeis_a271480.a m) := by
      linear_combination h6 - 4 * h5 + 5 * h4 - 5 * h2 + 4 * h1 - h0
    exact mul_left_cancel₀ (by norm_num) this
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
      show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega,
      show m + 6 - 6 = m by omega]
    exact hrec m
  · have hpoly : ((1 - X) ^ 5 * (1 + X) : PowerSeries ℤ) =
        1 - C 4 * X ^ 1 + C 5 * X ^ 2 - C 5 * X ^ 4 + C 4 * X ^ 5 - X ^ 6 := by
      simp only [map_ofNat]; ring
    have hrhs : (1 - 2 * X + X ^ 2 + 2 * X ^ 3 - X ^ 4 : PowerSeries ℤ) =
        1 - C 2 * X ^ 1 + X ^ 2 + C 2 * X ^ 3 - X ^ 4 := by
      simp only [map_ofNat]; ring
    rw [hpoly, hrhs]
    ext n
    simp only [mul_sub, mul_add, mul_one, mul_left_comm (mk _) (C _), map_sub, map_add,
      coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_one, coeff_C]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> norm_num [OMA.S_oeis_a271480.a]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      simp only [show 1 ≤ m + 6 by omega, show 2 ≤ m + 6 by omega, show 4 ≤ m + 6 by omega,
        show 5 ≤ m + 6 by omega, show 6 ≤ m + 6 by omega, if_true,
        show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
        show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega,
        show m + 6 - 6 = m by omega]
      rw [hrec m]
      split_ifs <;> first | omega | contradiction | ring
