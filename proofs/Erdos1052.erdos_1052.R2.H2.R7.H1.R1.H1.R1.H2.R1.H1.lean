import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.PrimeFin

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R2.H2.R7.H1.R1.H1.R1.H2.R2.H1.lean (via LTS Wiki)
-- Credit: @The-Little-Bee. Step H1 of #106567.
-- An even exponent contradicts the residue modulo three. For an odd
-- exponent, commute the two powers of 2 in ZMod p.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R1.H1 := by
  intro p a h m d
  by_contra! H
  obtain ⟨k, e⟩ : ∃ k, p+1 = 2^k :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      fun {q} u v => H q (Nat.mem_primeFactors.mpr ⟨u,v,by omega⟩)⟩
  rcases Nat.even_or_odd k with ⟨i,rfl⟩ | o
  · have : 2^(i+i) % 3 = 1 := by
      rw [← two_mul, pow_mul, Nat.pow_mod]
      simp
    omega
  have x := (ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at x
  have y := congrArg (fun n : ℕ => (n : ZMod p)) e
  push_cast at y
  simp at y
  have z := pow_right_comm (2 : ZMod p) a k
  rw [eq_neg_of_add_eq_zero_left x, o.neg_one_pow, ← y, one_pow] at z
  have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by
    push_cast
    rw [← one_add_one_eq_two, ← eq_neg_iff_add_eq_zero]
    exact z.symm)
  have := Nat.le_of_dvd (by decide : 0 < 2) this
  have := h.two_le
  omega
