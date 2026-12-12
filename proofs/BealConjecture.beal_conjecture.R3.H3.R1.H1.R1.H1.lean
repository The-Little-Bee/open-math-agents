import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1.H1 := by
  intro a b s t ha hb _ _ hs ht h
  have hd : a + b ∣ a ^ 3 + b ^ 3 := Odd.nat_add_dvd_pow_add_pow a b (by decide)
  have e : a ^ 3 + b ^ 3 = (s * t) ^ 3 := by
    rw [mul_pow, ← hs, ← h]
    exact (Nat.mul_div_cancel' hd).symm
  have hst : s * t ≠ 0 := by
    intro h0; rw [h0] at e; have : 0 < a ^ 3 := by positivity
    simp at e; omega
  have := fermatLastTheoremThree a b (s * t) ha.ne' hb.ne' hst
  exact this (by simpa using e)
