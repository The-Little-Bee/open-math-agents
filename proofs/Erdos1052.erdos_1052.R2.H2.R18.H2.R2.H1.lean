import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R2.H2.R18.H2.R2.H1`

Shows that for `b = 2 ^ a * (7 ^ 3 * C)` with `C` odd and coprime to `7 * 43`,
the factor `1 + 7 ^ 3 = 344 = 8 * 43` divides `u`, forcing `43 ∈ S`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2.H1 := by
  intro C a S hOdd hCop b u hS hBal
  have hC0 : C ≠ 0 := by
    rintro rfl
    simp at hOdd
  have h7CopC : Nat.Coprime 7 C := hCop.coprime_dvd_left (by decide)
  have h43CopC : Nat.Coprime 43 C := hCop.coprime_dvd_left (by decide)
  have h43ndvdC : ¬ 43 ∣ C := (Nat.Prime.coprime_iff_not_dvd (by decide)).mp h43CopC
  have h7ndvdC : ¬ 7 ∣ C := (Nat.Prime.coprime_iff_not_dvd (by decide)).mp h7CopC
  have hb0 : b ≠ 0 := by
    dsimp [b]
    positivity
  have h7mem : 7 ∈ b.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, ⟨2 ^ a * 7 ^ 2 * C, by dsimp [b]; ring⟩, hb0⟩
  have h7fac : b.factorization 7 = 3 := by
    have hp7 : Nat.Prime 7 := by decide
    dsimp [b]
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) hC0]
    change (2 ^ a).factorization 7 + ((7 ^ 3).factorization 7 + C.factorization 7) = 3
    have h1 : (2 ^ a).factorization 7 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd => by
        have := hp7.dvd_of_dvd_pow hd
        norm_num at this)
    have h2 : (7 ^ 3).factorization 7 = 3 := by
      rw [hp7.factorization_pow]
      simp
    have h3 : C.factorization 7 = 0 := Nat.factorization_eq_zero_of_not_dvd h7ndvdC
    rw [h1, h2, h3]
  have h43dvdFactor : 43 ∣ 1 + 7 ^ b.factorization 7 := by
    rw [h7fac]
    decide
  have h43dvdu : 43 ∣ u :=
    dvd_trans h43dvdFactor (Finset.dvd_prod_of_mem _ h7mem)
  have h43dvdLHS : 43 ∣ u * ∏ p ∈ S, (1 + p) :=
    dvd_mul_of_dvd_left h43dvdu _
  rw [hBal] at h43dvdLHS
  have hp43 : Nat.Prime 43 := by decide
  have h43ndvd2b : ¬ 43 ∣ 2 * b := by
    dsimp [b]
    intro hd
    rcases hp43.dvd_mul.mp hd with h2 | hrest
    · norm_num at h2
    · rcases hp43.dvd_mul.mp hrest with h2a | hrest2
      · have := hp43.dvd_of_dvd_pow h2a
        norm_num at this
      · rcases hp43.dvd_mul.mp hrest2 with h7 | hC
        · norm_num at h7
        · exact h43ndvdC hC
  have h43dvdProd : 43 ∣ ∏ p ∈ S, p := (hp43.dvd_mul.mp h43dvdLHS).resolve_left h43ndvd2b
  obtain ⟨p, hpS, h43dvdp⟩ := (hp43.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp h43dvdProd
  have hpEq : 43 = p := ((hS p hpS).eq_one_or_self_of_dvd 43 h43dvdp).resolve_left (by decide)
  simpa [← hpEq] using hpS
