import OMAReductions.R_oeis_a078611_R1

private def noDivisorFrom (m d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d < m then
      if m % d == 0 then false else noDivisorFrom m (d + 1) fuel
    else true

private theorem noDivisorFrom_sound (m d fuel : ℕ)
    (h : noDivisorFrom m d fuel = true) :
    ∀ k, d ≤ k → k < d + fuel → k < m → ¬ k ∣ m := by
  induction fuel generalizing d with
  | zero =>
    intro k hdk hlt
    omega
  | succ fuel ih =>
    intro k hdk hlt hkm
    have hdm : d < m := by omega
    simp only [noDivisorFrom, hdm, ↓reduceIte] at h
    split at h
    · simp at h
    · rename_i hmod
      by_cases hkd : k = d
      · subst hkd
        intro hdvd
        have : m % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [this] at hmod
      · exact ih (d + 1) h k (by omega) (by omega) hkm

private def isPrimeB (m : ℕ) : Bool :=
  decide (2 ≤ m) && noDivisorFrom m 2 30

private theorem isPrimeB_sound (m : ℕ) (hm : m ≤ 1000) (h : isPrimeB m = true) : m.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h2, hnd⟩
  by_contra hnp
  have hm1 : m ≠ 1 := by omega
  have hmf_prime : m.minFac.Prime := Nat.minFac_prime hm1
  have hmf_dvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hmf_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt32 : m.minFac < 32 := by nlinarith
  have hmf_ge2 : 2 ≤ m.minFac := hmf_prime.two_le
  have hmf_le : m.minFac ≤ m := Nat.minFac_le (by omega)
  have hmf_lt : m.minFac < m := by
    by_contra hge
    have heq : m.minFac = m := by omega
    exact hnp (heq ▸ hmf_prime)
  exact noDivisorFrom_sound m 2 30 hnd m.minFac hmf_ge2 (by omega) hmf_lt hmf_dvd

private def findKFrom (p k : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if k < p then
      if isPrimeB (p - k) && isPrimeB (p + k) then true
      else findKFrom p (k + 1) fuel
    else false

private theorem findKFrom_sound (p k fuel : ℕ) (hp : p ≤ 500) (hk : 0 < k)
    (h : findKFrom p k fuel = true) :
    ∃ j : ℕ, 0 < j ∧ j < p ∧ (p - j).Prime ∧ (p + j).Prime := by
  induction fuel generalizing k with
  | zero =>
    simp [findKFrom] at h
  | succ fuel ih =>
    simp only [findKFrom] at h
    split at h
    · rename_i hkp
      split at h
      · rename_i hpr
        simp only [Bool.and_eq_true] at hpr
        refine ⟨k, hk, hkp, ?_, ?_⟩
        · exact isPrimeB_sound (p - k) (by omega) hpr.1
        · exact isPrimeB_sound (p + k) (by omega) hpr.2
      · exact ih (k + 1) (by omega) h
    · simp at h

private def checkRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => findKFrom start 1 85 && checkRange (start + 1) fuel

private theorem checkRange_sound (start fuel : ℕ) (h : checkRange start fuel = true) :
    ∀ p, start ≤ p → p < start + fuel → findKFrom p 1 85 = true := by
  induction fuel generalizing start with
  | zero =>
    intro p h1 h2
    omega
  | succ fuel ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    intro p h1 h2
    by_cases heq : p = start
    · subst heq
      exact h.1
    · exact ih (start + 1) h.2 p (by omega) (by omega)

private theorem check_all : checkRange 4 497 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a078611_R1.H1 := by
  intro p _hp h3 h500
  have hfind : findKFrom p 1 85 = true :=
    checkRange_sound 4 497 check_all p (by omega) (by omega)
  exact findKFrom_sound p 1 85 h500 (by omega) hfind
