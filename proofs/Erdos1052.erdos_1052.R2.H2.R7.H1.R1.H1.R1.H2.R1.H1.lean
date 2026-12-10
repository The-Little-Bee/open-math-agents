import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.PrimeFin

-- Credit: @The-Little-Bee with Codex. Step H1 of @bennybuoy's reduction.
-- If p + 1 = 2^k, reduction modulo 3 forces k odd. Then modulo p,
-- raising 2^a to k gives -1, while raising 2^k to a gives 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R1.H1 := by
  intro p a hp hp3 hdiv
  by_contra hn
  have he := Nat.eq_prime_pow_of_unique_prime_dvd (p := 2) (Nat.succ_ne_zero p)
    (fun hq hd => by
      by_contra hne
      exact hn ⟨_, Nat.mem_primeFactors.mpr ⟨hq, hd, Nat.succ_ne_zero p⟩, hne⟩)
  let k := (p + 1).primeFactorsList.length
  change p + 1 = 2 ^ k at he
  have hk : Odd k := by
    rcases Nat.even_or_odd k with ev | od
    · have h : (2 : ZMod 3) ^ k = 2 := by
        have hm : (p : ZMod 3) = 1 := by
          have hmod : p ≡ 1 [MOD 3] := hp3
          simpa using (ZMod.natCast_eq_natCast_iff p 1 3).mpr hmod
        simpa [hm, one_add_one_eq_two] using congrArg (fun t : ℕ => (t : ZMod 3)) he.symm
      rw [show (2 : ZMod 3) = -1 by decide, ev.neg_one_pow] at h
      exact False.elim ((by decide : (1 : ZMod 3) ≠ -1) h)
    · exact od
  have ha : (2 : ZMod p) ^ a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2^a + 1) p).mpr hdiv
    exact eq_neg_of_add_eq_zero_left (by simpa using hz)
  have hpk : (2 : ZMod p) ^ k = 1 := by
    simpa using congrArg (fun t : ℕ => (t : ZMod p)) he.symm
  have h : (-1 : ZMod p) = 1 := by
    calc
      (-1 : ZMod p) = ((2 : ZMod p)^a)^k := by rw [ha, hk.neg_one_pow]
      _ = ((2 : ZMod p)^k)^a := by rw [← pow_mul, Nat.mul_comm a, pow_mul]
      _ = 1 := by rw [hpk, one_pow]
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by
    simpa [one_add_one_eq_two] using congrArg (fun x : ZMod p => x + 1) h.symm)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  have := hp.two_le
  omega
