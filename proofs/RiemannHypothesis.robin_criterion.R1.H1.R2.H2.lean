import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R2
import Mathlib

/-!
Proof of `RiemannHypothesis.robin_criterion.R1.H1.R2.H2`:
Robin's inequality holds for every integer `5040 < n < 131072`.
Uses the multiplicative weight `W(n) = (σ₁(n)/n)^28 / n` bounded in three regimes
(`(5040, 10079]`, `[10080, 15119]`, `[15120, 131071]`) and a 17-interval `log log` step chain.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R2.ProofH2

open Real
open scoped ArithmeticFunction.sigma

private noncomputable def W (n : ℕ) : ℚ :=
  ((σ 1 n : ℚ) / (n : ℚ)) ^ 28 / (n : ℚ)

private lemma sigma_one_pos {n : ℕ} (hn : 0 < n) : 0 < σ 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩
  have hle : (1 : ℕ) ^ 1 ≤ ∑ d ∈ n.divisors, d ^ 1 :=
    Finset.single_le_sum (f := fun d : ℕ => d ^ 1) (fun _ _ => Nat.zero_le _) h1
  omega

private lemma W_pos {n : ℕ} (hn : 0 < n) : 0 < W n := by
  unfold W
  have h1 : (0 : ℚ) < (σ 1 n : ℚ) := by exact_mod_cast sigma_one_pos hn
  have h2 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  positivity

private lemma W_one : W 1 = 1 := by
  unfold W
  simp

private lemma W_mul_of_coprime {m n : ℕ} (h : m.Coprime n) : W (m * n) = W m * W n := by
  unfold W
  have hsig : σ 1 (m * n) = σ 1 m * σ 1 n :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  rw [hsig]
  push_cast
  ring

private lemma geom_sum_nat (p k : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ i ∈ Finset.range (k + 1), p ^ i) + 1 = p ^ (k + 1) := by
  induction k with
  | zero =>
    simp
    omega
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, Nat.add_right_comm, ih]
    have hmul : p ^ (k + 1) + (p - 1) * p ^ (k + 1) = p * p ^ (k + 1) := by
      have h1 : 1 + (p - 1) = p := by omega
      calc p ^ (k + 1) + (p - 1) * p ^ (k + 1)
          = (1 + (p - 1)) * p ^ (k + 1) := by ring
        _ = p * p ^ (k + 1) := by rw [h1]
    rw [hmul]
    ring

private lemma sigma_prime_pow_formula {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p - 1) * σ 1 (p ^ k) + 1 = p ^ (k + 1) := by
  have hsum : σ 1 (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
    rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
    simp
  rw [hsum]
  exact geom_sum_nat p k hp.one_le

private lemma sigma_prime_pow_div_lt {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (σ 1 (p ^ k) : ℚ) / (p ^ k : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := by
  have hform := sigma_prime_pow_formula hp k
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr hp1
  have hpk : (0 : ℚ) < (p ^ k : ℚ) := by positivity
  have hlt_nat : (p - 1) * σ 1 (p ^ k) < p ^ (k + 1) := by omega
  have hlt : ((p : ℚ) - 1) * (σ 1 (p ^ k) : ℚ) < (p : ℚ) * (p ^ k : ℚ) := by
    have hsub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub hp.one_le
    have hcast : (((p - 1) * σ 1 (p ^ k) : ℕ) : ℚ) < ((p ^ (k + 1) : ℕ) : ℚ) := by
      exact_mod_cast hlt_nat
    push_cast at hcast
    rw [hsub] at hcast
    simpa [pow_succ'] using hcast
  rw [div_lt_div_iff₀ hpk hpm1]
  linarith

private lemma W_prime_pow_lt_of_ge {p : ℕ} (hp : p.Prime) {k kt : ℕ} (hk : kt ≤ k) :
    W (p ^ k) < ((p : ℚ) / ((p : ℚ) - 1)) ^ 28 / (p ^ kt : ℚ) := by
  unfold W
  push_cast
  have hratio : (σ 1 (p ^ k) : ℚ) / (p ^ k : ℚ) < (p : ℚ) / ((p : ℚ) - 1) :=
    sigma_prime_pow_div_lt hp k
  have hratio_nonneg : (0 : ℚ) ≤ (σ 1 (p ^ k) : ℚ) / (p ^ k : ℚ) := by positivity
  have hpow : ((σ 1 (p ^ k) : ℚ) / (p ^ k : ℚ)) ^ 28 < ((p : ℚ) / ((p : ℚ) - 1)) ^ 28 :=
    pow_lt_pow_left₀ hratio hratio_nonneg (by decide)
  have hpk_ge : (p ^ kt : ℚ) ≤ (p ^ k : ℚ) := by
    exact_mod_cast Nat.pow_le_pow_right hp.pos hk
  have hkt_pos : (0 : ℚ) < (p ^ kt : ℚ) := by exact_mod_cast Nat.pow_pos hp.pos
  have hpk_pos : (0 : ℚ) < (p ^ k : ℚ) := lt_of_lt_of_le hkt_pos hpk_ge
  have h1 : ((σ 1 (p ^ k) : ℚ) / (p ^ k : ℚ)) ^ 28 / (p ^ k : ℚ)
      < ((p : ℚ) / ((p : ℚ) - 1)) ^ 28 / (p ^ k : ℚ) :=
    div_lt_div_of_pos_right hpow hpk_pos
  have h2 : ((p : ℚ) / ((p : ℚ) - 1)) ^ 28 / (p ^ k : ℚ)
      ≤ ((p : ℚ) / ((p : ℚ) - 1)) ^ 28 / (p ^ kt : ℚ) :=
    div_le_div_of_nonneg_left (by
      have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
      exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 28) hkt_pos hpk_ge
  exact lt_of_lt_of_le h1 h2

private lemma W_prime_ge_13_lt_one {p k : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) (hk : 1 ≤ k) :
    W (p ^ k) < 1 := by
  have h1 := W_prime_pow_lt_of_ge hp hk
  have hp_q : (13 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp13
  have hfrac : (p : ℚ) / ((p : ℚ) - 1) ≤ (13 : ℚ) / 12 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hpow : ((p : ℚ) / ((p : ℚ) - 1)) ^ 28 ≤ ((13 : ℚ) / 12) ^ 28 :=
    pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hfrac 28
  have hdiv : ((p : ℚ) / ((p : ℚ) - 1)) ^ 28 / (p ^ 1 : ℚ) ≤ ((13 : ℚ) / 12) ^ 28 / 13 := by
    rw [pow_one]
    calc ((p : ℚ) / ((p : ℚ) - 1)) ^ 28 / (p : ℚ)
        ≤ ((13 : ℚ) / 12) ^ 28 / (p : ℚ) := div_le_div_of_nonneg_right hpow (by linarith)
      _ ≤ ((13 : ℚ) / 12) ^ 28 / 13 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hp_q
  have hnum : ((13 : ℚ) / 12) ^ 28 / 13 < 1 := by norm_num
  linarith

private lemma sigma_2_pow (k : ℕ) : σ 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
  have h := sigma_prime_pow_formula Nat.prime_two k
  omega

private lemma W_two_bounds (k : ℕ) :
    W (2 ^ k) ≤ W (2 ^ 4) ∧
    ((k ≤ 2 ∨ 6 ≤ k) → W (2 ^ k) ≤ (68 : ℚ) / 100 * W (2 ^ 4)) ∧
    ((k ≠ 3 ∧ k ≠ 4) → W (2 ^ k) ≤ (79 : ℚ) / 100 * W (2 ^ 4)) := by
  have hW4 : W (2 ^ 4) = ((31 : ℚ) / 16) ^ 28 / 16 := by
    unfold W; rw [sigma_2_pow 4]; norm_num
  have hW4_pos : 0 < W (2 ^ 4) := W_pos (by positivity)
  have h68 : (k ≤ 2 ∨ 6 ≤ k) → W (2 ^ k) ≤ (68 : ℚ) / 100 * W (2 ^ 4) := by
    intro hk
    rcases hk with hk2 | hk6
    · interval_cases k
      · rw [hW4]; unfold W; rw [sigma_2_pow 0]; norm_num
      · rw [hW4]; unfold W; rw [sigma_2_pow 1]; norm_num
      · rw [hW4]; unfold W; rw [sigma_2_pow 2]; norm_num
    · have hb := W_prime_pow_lt_of_ge Nat.prime_two hk6
      rw [hW4]
      have hnum : ((2 : ℚ) / ((2 : ℚ) - 1)) ^ 28 / (2 ^ 6 : ℚ) ≤
          (68 : ℚ) / 100 * (((31 : ℚ) / 16) ^ 28 / 16) := by norm_num
      linarith
  have h79 : (k ≠ 3 ∧ k ≠ 4) → W (2 ^ k) ≤ (79 : ℚ) / 100 * W (2 ^ 4) := by
    rintro ⟨h3, h4⟩
    by_cases h5 : k = 5
    · subst h5; rw [hW4]; unfold W; rw [sigma_2_pow 5]; norm_num
    · have hcase : k ≤ 2 ∨ 6 ≤ k := by omega
      have h := h68 hcase
      exact le_trans h (mul_le_mul_of_nonneg_right (by norm_num) hW4_pos.le)
  refine ⟨?_, h68, h79⟩
  by_cases h4 : k = 4
  · rw [h4]
  · by_cases h3 : k = 3
    · subst h3; rw [hW4]; unfold W; rw [sigma_2_pow 3]; norm_num
    · have h := h79 ⟨h3, h4⟩
      have hle : (79 : ℚ) / 100 * W (2 ^ 4) ≤ 1 * W (2 ^ 4) :=
        mul_le_mul_of_nonneg_right (by norm_num) hW4_pos.le
      rw [one_mul] at hle
      exact le_trans h hle

private lemma W_three_bounds (k : ℕ) :
    W (3 ^ k) ≤ W (3 ^ 2) ∧ (k ≠ 2 → W (3 ^ k) ≤ (68 : ℚ) / 100 * W (3 ^ 2)) := by
  have hs0 : σ 1 (3 ^ 0) = 1 := by have h := sigma_prime_pow_formula Nat.prime_three 0; omega
  have hs1 : σ 1 (3 ^ 1) = 4 := by have h := sigma_prime_pow_formula Nat.prime_three 1; omega
  have hs2 : σ 1 (3 ^ 2) = 13 := by have h := sigma_prime_pow_formula Nat.prime_three 2; omega
  have hs3 : σ 1 (3 ^ 3) = 40 := by have h := sigma_prime_pow_formula Nat.prime_three 3; omega
  have hW2 : W (3 ^ 2) = ((13 : ℚ) / 9) ^ 28 / 9 := by
    unfold W; rw [hs2]; norm_num
  have hW2_pos : 0 < W (3 ^ 2) := W_pos (by positivity)
  have h68 : k ≠ 2 → W (3 ^ k) ≤ (68 : ℚ) / 100 * W (3 ^ 2) := by
    intro hk
    by_cases h4 : 4 ≤ k
    · have hb := W_prime_pow_lt_of_ge Nat.prime_three h4
      rw [hW2]
      have hnum : ((3 : ℚ) / ((3 : ℚ) - 1)) ^ 28 / (3 ^ 4 : ℚ) ≤
          (68 : ℚ) / 100 * (((13 : ℚ) / 9) ^ 28 / 9) := by norm_num
      linarith
    · interval_cases k
      · rw [hW2]; unfold W; rw [hs0]; norm_num
      · rw [hW2]; unfold W; rw [hs1]; norm_num
      · contradiction
      · rw [hW2]; unfold W; rw [hs3]; norm_num
  refine ⟨?_, h68⟩
  by_cases h2 : k = 2
  · rw [h2]
  · have h := h68 h2
    have hle : (68 : ℚ) / 100 * W (3 ^ 2) ≤ 1 * W (3 ^ 2) :=
      mul_le_mul_of_nonneg_right (by norm_num) hW2_pos.le
    rw [one_mul] at hle
    exact le_trans h hle

private lemma W_five_bounds (k : ℕ) :
    W (5 ^ k) ≤ W (5 ^ 1) ∧ (k ≠ 1 → W (5 ^ k) ≤ (68 : ℚ) / 100 * W (5 ^ 1)) := by
  have hs0 : σ 1 (5 ^ 0) = 1 := by have h := sigma_prime_pow_formula Nat.prime_five 0; omega
  have hs1 : σ 1 (5 ^ 1) = 6 := by have h := sigma_prime_pow_formula Nat.prime_five 1; omega
  have hW1 : W (5 ^ 1) = ((6 : ℚ) / 5) ^ 28 / 5 := by
    unfold W; rw [hs1]; norm_num
  have hW1_pos : 0 < W (5 ^ 1) := W_pos (by positivity)
  have h68 : k ≠ 1 → W (5 ^ k) ≤ (68 : ℚ) / 100 * W (5 ^ 1) := by
    intro hk
    by_cases h2 : 2 ≤ k
    · have hb := W_prime_pow_lt_of_ge Nat.prime_five h2
      rw [hW1]
      have hnum : ((5 : ℚ) / ((5 : ℚ) - 1)) ^ 28 / (5 ^ 2 : ℚ) ≤
          (68 : ℚ) / 100 * (((6 : ℚ) / 5) ^ 28 / 5) := by norm_num
      linarith
    · interval_cases k
      · rw [hW1]; unfold W; rw [hs0]; norm_num
      · contradiction
  refine ⟨?_, h68⟩
  by_cases h1 : k = 1
  · rw [h1]
  · have h := h68 h1
    have hle : (68 : ℚ) / 100 * W (5 ^ 1) ≤ 1 * W (5 ^ 1) :=
      mul_le_mul_of_nonneg_right (by norm_num) hW1_pos.le
    rw [one_mul] at hle
    exact le_trans h hle

private lemma W_seven_bounds (k : ℕ) :
    W (7 ^ k) ≤ W (7 ^ 1) ∧ (k ≠ 1 → W (7 ^ k) ≤ (68 : ℚ) / 100 * W (7 ^ 1)) := by
  have hp7 : Nat.Prime 7 := by decide
  have hs0 : σ 1 (7 ^ 0) = 1 := by have h := sigma_prime_pow_formula hp7 0; omega
  have hs1 : σ 1 (7 ^ 1) = 8 := by have h := sigma_prime_pow_formula hp7 1; omega
  have hW1 : W (7 ^ 1) = ((8 : ℚ) / 7) ^ 28 / 7 := by
    unfold W; rw [hs1]; norm_num
  have hW1_pos : 0 < W (7 ^ 1) := W_pos (by positivity)
  have h68 : k ≠ 1 → W (7 ^ k) ≤ (68 : ℚ) / 100 * W (7 ^ 1) := by
    intro hk
    by_cases h2 : 2 ≤ k
    · have hb := W_prime_pow_lt_of_ge hp7 h2
      rw [hW1]
      have hnum : ((7 : ℚ) / ((7 : ℚ) - 1)) ^ 28 / (7 ^ 2 : ℚ) ≤
          (68 : ℚ) / 100 * (((8 : ℚ) / 7) ^ 28 / 7) := by norm_num
      linarith
    · interval_cases k
      · rw [hW1]; unfold W; rw [hs0]; norm_num
      · contradiction
  refine ⟨?_, h68⟩
  by_cases h1 : k = 1
  · rw [h1]
  · have h := h68 h1
    have hle : (68 : ℚ) / 100 * W (7 ^ 1) ≤ 1 * W (7 ^ 1) :=
      mul_le_mul_of_nonneg_right (by norm_num) hW1_pos.le
    rw [one_mul] at hle
    exact le_trans h hle

private lemma W_eleven_le (k : ℕ) : W (11 ^ k) ≤ W (11 ^ 1) := by
  have hp11 : Nat.Prime 11 := by decide
  have hs0 : σ 1 (11 ^ 0) = 1 := by have h := sigma_prime_pow_formula hp11 0; omega
  have hs1 : σ 1 (11 ^ 1) = 12 := by have h := sigma_prime_pow_formula hp11 1; omega
  have hW1 : W (11 ^ 1) = ((12 : ℚ) / 11) ^ 28 / 11 := by
    unfold W; rw [hs1]; norm_num
  by_cases h1 : k = 1
  · rw [h1]
  · by_cases h2 : 2 ≤ k
    · have hb := W_prime_pow_lt_of_ge hp11 h2
      rw [hW1]
      have hnum : ((11 : ℚ) / ((11 : ℚ) - 1)) ^ 28 / (11 ^ 2 : ℚ) < ((12 : ℚ) / 11) ^ 28 / 11 := by
        norm_num
      linarith
    · interval_cases k
      · rw [hW1]; unfold W; rw [hs0]; norm_num
      · contradiction

private lemma split_prime_pow_aux {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 0 < n → ∃ k r : ℕ, 0 < r ∧ n = p ^ k * r ∧ (p ^ k).Coprime r ∧ ¬ p ∣ r := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm_pos : 0 < m := by
        by_contra h0
        have : m = 0 := by omega
        subst this
        simp at hn
      have hm_lt : m < p * m := by nlinarith [hp.two_le]
      obtain ⟨k, r, hr, hmr, hcop, hnd⟩ := ih m hm_lt hm_pos
      refine ⟨k + 1, r, hr, ?_, ?_, hnd⟩
      · rw [hmr, pow_succ']; ring
      · exact Nat.Coprime.pow_left (k + 1) (hp.coprime_iff_not_dvd.mpr hnd)
    · exact ⟨0, n, hn, by simp, by simp, hd⟩

private lemma split_prime_pow {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ∃ k r : ℕ, 0 < r ∧ n = p ^ k * r ∧ (p ^ k).Coprime r ∧ ¬ p ∣ r :=
  split_prime_pow_aux hp n hn

private lemma prime_ge_13_of_not_small {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7) (h11 : p ≠ 11) : 13 ≤ p := by
  by_contra h
  have hlt : p < 13 := by omega
  interval_cases p <;> first | contradiction | norm_num at hp

private lemma W_rough_le_one :
    ∀ m : ℕ, 0 < m → ¬ 2 ∣ m → ¬ 3 ∣ m → ¬ 5 ∣ m → ¬ 7 ∣ m → ¬ 11 ∣ m → W m ≤ 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm h2 h3 h5 h7 h11
    by_cases hm1 : m = 1
    · subst hm1; exact le_of_eq W_one
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpd : p ∣ m := Nat.minFac_dvd m
      have hp13 : 13 ≤ p := prime_ge_13_of_not_small hp
        (fun e => h2 (e ▸ hpd)) (fun e => h3 (e ▸ hpd))
        (fun e => h5 (e ▸ hpd)) (fun e => h7 (e ▸ hpd))
        (fun e => h11 (e ▸ hpd))
      obtain ⟨k, r, hr, hmr, hcop, hnd⟩ := split_prime_pow hp hm
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk : k = 0 := by omega
        subst hk
        simp at hmr
        exact hnd (hmr ▸ hpd)
      have hr_dvd : r ∣ m := ⟨p ^ k, by rw [hmr, mul_comm]⟩
      have hpk_gt1 : 1 < p ^ k := by
        calc 1 < 13 := by decide
          _ ≤ p := hp13
          _ = p ^ 1 := (pow_one _).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1
      have hr_lt : r < m := by nlinarith
      have hih := ih r hr_lt hr
        (fun hd => h2 (dvd_trans hd hr_dvd))
        (fun hd => h3 (dvd_trans hd hr_dvd))
        (fun hd => h5 (dvd_trans hd hr_dvd))
        (fun hd => h7 (dvd_trans hd hr_dvd))
        (fun hd => h11 (dvd_trans hd hr_dvd))
      have hWpk : W (p ^ k) < 1 := W_prime_ge_13_lt_one hp hp13 hk1
      have hWm : W m = W (p ^ k) * W r := by rw [hmr, W_mul_of_coprime hcop]
      rw [hWm]
      have hWr_pos : 0 < W r := W_pos hr
      nlinarith

private lemma W_55440_prod :
    W 55440 = W (2 ^ 4) * W (3 ^ 2) * W (5 ^ 1) * W (7 ^ 1) * W (11 ^ 1) := by
  have h1 : 55440 = 2 ^ 4 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 := by norm_num
  rw [h1]
  rw [W_mul_of_coprime (by decide : (2 ^ 4 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1).Coprime (11 ^ 1))]
  rw [W_mul_of_coprime (by decide : (2 ^ 4 * 3 ^ 2 * 5 ^ 1).Coprime (7 ^ 1))]
  rw [W_mul_of_coprime (by decide : (2 ^ 4 * 3 ^ 2).Coprime (5 ^ 1))]
  rw [W_mul_of_coprime (by decide : (2 ^ 4).Coprime (3 ^ 2))]

private lemma W_55440_val : W 55440 = ((1612 : ℚ) / 385) ^ 28 / 55440 := by
  rw [W_55440_prod]
  have hs2 : σ 1 (2 ^ 4) = 31 := by rw [sigma_2_pow 4]; norm_num
  have hs3 : σ 1 (3 ^ 2) = 13 := by have h := sigma_prime_pow_formula Nat.prime_three 2; omega
  have hs5 : σ 1 (5 ^ 1) = 6 := by have h := sigma_prime_pow_formula Nat.prime_five 1; omega
  have hs7 : σ 1 (7 ^ 1) = 8 := by have h := sigma_prime_pow_formula (by decide : Nat.Prime 7) 1; omega
  have hs11 : σ 1 (11 ^ 1) = 12 := by have h := sigma_prime_pow_formula (by decide : Nat.Prime 11) 1; omega
  unfold W
  rw [hs2, hs3, hs5, hs7, hs11]
  norm_num

private lemma mul6_le {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℚ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6)
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) :
    a1 * a2 * a3 * a4 * a5 * a6 ≤ b1 * b2 * b3 * b4 * b5 * b6 := by
  have hb1 : 0 ≤ b1 := le_trans ha1 h1
  have hb2 : 0 ≤ b2 := le_trans ha2 h2
  have hb3 : 0 ≤ b3 := le_trans ha3 h3
  have hb4 : 0 ≤ b4 := le_trans ha4 h4
  have hb5 : 0 ≤ b5 := le_trans ha5 h5
  have h12 : a1 * a2 ≤ b1 * b2 := mul_le_mul h1 h2 ha2 hb1
  have h123 : a1 * a2 * a3 ≤ b1 * b2 * b3 := mul_le_mul h12 h3 ha3 (mul_nonneg hb1 hb2)
  have h1234 : a1 * a2 * a3 * a4 ≤ b1 * b2 * b3 * b4 :=
    mul_le_mul h123 h4 ha4 (mul_nonneg (mul_nonneg hb1 hb2) hb3)
  have h12345 : a1 * a2 * a3 * a4 * a5 ≤ b1 * b2 * b3 * b4 * b5 :=
    mul_le_mul h1234 h5 ha5 (mul_nonneg (mul_nonneg (mul_nonneg hb1 hb2) hb3) hb4)
  exact mul_le_mul h12345 h6 ha6 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb1 hb2) hb3) hb4) hb5)

private lemma W_le_W_55440 {n : ℕ} (hn : 0 < n) : W n ≤ W 55440 := by
  obtain ⟨a, r1, hr1, h1, hc1, hnd2⟩ := split_prime_pow Nat.prime_two hn
  obtain ⟨b, r2, hr2, h2, hc2, hnd3⟩ := split_prime_pow Nat.prime_three hr1
  obtain ⟨c, r3, hr3, h3, hc3, hnd5⟩ := split_prime_pow Nat.prime_five hr2
  obtain ⟨d, r4, hr4, h4, hc4, hnd7⟩ := split_prime_pow (by decide : Nat.Prime 7) hr3
  obtain ⟨e, m, hm, h5, hc5, hnd11⟩ := split_prime_pow (by decide : Nat.Prime 11) hr4
  have hWn : W n = W (2 ^ a) * W (3 ^ b) * W (5 ^ c) * W (7 ^ d) * W (11 ^ e) * W m := by
    rw [h1, W_mul_of_coprime hc1, h2, W_mul_of_coprime hc2, h3, W_mul_of_coprime hc3,
      h4, W_mul_of_coprime hc4, h5, W_mul_of_coprime hc5]
    ring
  have hm_nd2 : ¬ 2 ∣ m := fun hd => hnd2 (dvd_trans hd (by rw [h2, h3, h4, h5]; exact ⟨3 ^ b * (5 ^ c * (7 ^ d * 11 ^ e)), by ring⟩))
  have hm_nd3 : ¬ 3 ∣ m := fun hd => hnd3 (dvd_trans hd (by rw [h3, h4, h5]; exact ⟨5 ^ c * (7 ^ d * 11 ^ e), by ring⟩))
  have hm_nd5 : ¬ 5 ∣ m := fun hd => hnd5 (dvd_trans hd (by rw [h4, h5]; exact ⟨7 ^ d * 11 ^ e, by ring⟩))
  have hm_nd7 : ¬ 7 ∣ m := fun hd => hnd7 (dvd_trans hd (by rw [h5]; exact ⟨11 ^ e, by ring⟩))
  rw [hWn, W_55440_prod]
  have h := mul6_le
    (W_pos (by positivity)).le (W_pos (by positivity)).le (W_pos (by positivity)).le
    (W_pos (by positivity)).le (W_pos (by positivity)).le (W_pos hm).le
    (W_two_bounds a).1 (W_three_bounds b).1 (W_five_bounds c).1 (W_seven_bounds d).1
    (W_eleven_le e) (W_rough_le_one m hm hm_nd2 hm_nd3 hm_nd5 hm_nd7 hnd11)
  linarith

private lemma W_regime1 {n : ℕ} (hlo : 5040 < n) (hhi : n < 10080) :
    W n ≤ (68 : ℚ) / 100 * W 55440 := by
  have hn : 0 < n := by omega
  obtain ⟨a, r1, hr1, h1, hc1, hnd2⟩ := split_prime_pow Nat.prime_two hn
  obtain ⟨b, r2, hr2, h2, hc2, hnd3⟩ := split_prime_pow Nat.prime_three hr1
  obtain ⟨c, r3, hr3, h3, hc3, hnd5⟩ := split_prime_pow Nat.prime_five hr2
  obtain ⟨d, r4, hr4, h4, hc4, hnd7⟩ := split_prime_pow (by decide : Nat.Prime 7) hr3
  obtain ⟨e, m, hm, h5, hc5, hnd11⟩ := split_prime_pow (by decide : Nat.Prime 11) hr4
  have hfac : n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * (11 ^ e * m) := by
    rw [h1, h2, h3, h4, h5]; ring
  have hWn : W n = W (2 ^ a) * W (3 ^ b) * W (5 ^ c) * W (7 ^ d) * W (11 ^ e) * W m := by
    rw [h1, W_mul_of_coprime hc1, h2, W_mul_of_coprime hc2, h3, W_mul_of_coprime hc3,
      h4, W_mul_of_coprime hc4, h5, W_mul_of_coprime hc5]
    ring
  have hm_nd2 : ¬ 2 ∣ m := fun hd => hnd2 (dvd_trans hd (by rw [h2, h3, h4, h5]; exact ⟨3 ^ b * (5 ^ c * (7 ^ d * 11 ^ e)), by ring⟩))
  have hm_nd3 : ¬ 3 ∣ m := fun hd => hnd3 (dvd_trans hd (by rw [h3, h4, h5]; exact ⟨5 ^ c * (7 ^ d * 11 ^ e), by ring⟩))
  have hm_nd5 : ¬ 5 ∣ m := fun hd => hnd5 (dvd_trans hd (by rw [h4, h5]; exact ⟨7 ^ d * 11 ^ e, by ring⟩))
  have hm_nd7 : ¬ 7 ∣ m := fun hd => hnd7 (dvd_trans hd (by rw [h5]; exact ⟨11 ^ e, by ring⟩))
  have hmle := W_rough_le_one m hm hm_nd2 hm_nd3 hm_nd5 hm_nd7 hnd11
  rw [hWn, W_55440_prod]
  by_cases ha : a ≤ 2 ∨ 6 ≤ a
  · have h := mul6_le
      (W_pos (by positivity)).le (W_pos (by positivity)).le (W_pos (by positivity)).le
      (W_pos (by positivity)).le (W_pos (by positivity)).le (W_pos hm).le
      ((W_two_bounds a).2.1 ha) (W_three_bounds b).1 (W_five_bounds c).1 (W_seven_bounds d).1
      (W_eleven_le e) hmle
    linarith
  by_cases hb : b ≠ 2
  · have h := mul6_le
      (W_pos (by positivity)).le (W_pos (by positivity)).le (W_pos (by positivity)).le
      (W_pos (by positivity)).le (W_pos (by positivity)).le (W_pos hm).le
      (W_two_bounds a).1 ((W_three_bounds b).2 hb) (W_five_bounds c).1 (W_seven_bounds d).1
      (W_eleven_le e) hmle
    linarith
  by_cases hc : c ≠ 1
  · have h := mul6_le
      (W_pos (by positivity)).le (W_pos (by positivity)).le (W_pos (by positivity)).le
      (W_pos (by positivity)).le (W_pos (by positivity)).le (W_pos hm).le
      (W_two_bounds a).1 (W_three_bounds b).1 ((W_five_bounds c).2 hc) (W_seven_bounds d).1
      (W_eleven_le e) hmle
    linarith
  by_cases hd : d ≠ 1
  · have h := mul6_le
      (W_pos (by positivity)).le (W_pos (by positivity)).le (W_pos (by positivity)).le
      (W_pos (by positivity)).le (W_pos (by positivity)).le (W_pos hm).le
      (W_two_bounds a).1 (W_three_bounds b).1 (W_five_bounds c).1 ((W_seven_bounds d).2 hd)
      (W_eleven_le e) hmle
    linarith
  exfalso
  have hb2 : b = 2 := by omega
  have hc1' : c = 1 := by omega
  have hd1' : d = 1 := by omega
  have ha35 : a = 3 ∨ a = 4 ∨ a = 5 := by omega
  set K := 11 ^ e * m
  have hK_pos : 0 < K := Nat.mul_pos (by positivity) hm
  have hK_nd3 : ¬ 3 ∣ K := by
    intro hd3
    rcases Nat.prime_three.dvd_mul.mp hd3 with h11 | h3m
    · have h311 : 3 ∣ 11 := Nat.prime_three.dvd_of_dvd_pow h11
      omega
    · exact hm_nd3 h3m
  rw [hb2, hc1', hd1'] at hfac
  rcases ha35 with rfl | rfl | rfl
  · have hK3 : K = 3 := by omega
    rw [hK3] at hK_nd3
    exact hK_nd3 (dvd_refl 3)
  · omega
  · omega

private lemma W_regime2 {n : ℕ} (hlo : 10080 ≤ n) (hhi : n < 15120) :
    W n ≤ (79 : ℚ) / 100 * W 55440 := by
  have hn : 0 < n := by omega
  obtain ⟨a, r1, hr1, h1, hc1, hnd2⟩ := split_prime_pow Nat.prime_two hn
  obtain ⟨b, r2, hr2, h2, hc2, hnd3⟩ := split_prime_pow Nat.prime_three hr1
  obtain ⟨c, r3, hr3, h3, hc3, hnd5⟩ := split_prime_pow Nat.prime_five hr2
  obtain ⟨d, r4, hr4, h4, hc4, hnd7⟩ := split_prime_pow (by decide : Nat.Prime 7) hr3
  obtain ⟨e, m, hm, h5, hc5, hnd11⟩ := split_prime_pow (by decide : Nat.Prime 11) hr4
  have hfac : n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * (11 ^ e * m) := by
    rw [h1, h2, h3, h4, h5]; ring
  have hWn : W n = W (2 ^ a) * W (3 ^ b) * W (5 ^ c) * W (7 ^ d) * W (11 ^ e) * W m := by
    rw [h1, W_mul_of_coprime hc1, h2, W_mul_of_coprime hc2, h3, W_mul_of_coprime hc3,
      h4, W_mul_of_coprime hc4, h5, W_mul_of_coprime hc5]
    ring
  have hm_nd2 : ¬ 2 ∣ m := fun hd => hnd2 (dvd_trans hd (by rw [h2, h3, h4, h5]; exact ⟨3 ^ b * (5 ^ c * (7 ^ d * 11 ^ e)), by ring⟩))
  have hm_nd3 : ¬ 3 ∣ m := fun hd => hnd3 (dvd_trans hd (by rw [h3, h4, h5]; exact ⟨5 ^ c * (7 ^ d * 11 ^ e), by ring⟩))
  have hm_nd5 : ¬ 5 ∣ m := fun hd => hnd5 (dvd_trans hd (by rw [h4, h5]; exact ⟨7 ^ d * 11 ^ e, by ring⟩))
  have hm_nd7 : ¬ 7 ∣ m := fun hd => hnd7 (dvd_trans hd (by rw [h5]; exact ⟨11 ^ e, by ring⟩))
  have hmle := W_rough_le_one m hm hm_nd2 hm_nd3 hm_nd5 hm_nd7 hnd11
  have hW_pos : 0 < W (2 ^ 4) * W (3 ^ 2) * W (5 ^ 1) * W (7 ^ 1) * W (11 ^ 1) := by
    have := W_pos (by positivity : 0 < 2 ^ 4)
    have := W_pos (by positivity : 0 < 3 ^ 2)
    have := W_pos (by positivity : 0 < 5 ^ 1)
    have := W_pos (by positivity : 0 < 7 ^ 1)
    have := W_pos (by positivity : 0 < 11 ^ 1)
    positivity
  rw [hWn, W_55440_prod]
  by_cases ha : a ≠ 3 ∧ a ≠ 4
  · have h := mul6_le
      (W_pos (by positivity)).le (W_pos (by positivity)).le (W_pos (by positivity)).le
      (W_pos (by positivity)).le (W_pos (by positivity)).le (W_pos hm).le
      ((W_two_bounds a).2.2 ha) (W_three_bounds b).1 (W_five_bounds c).1 (W_seven_bounds d).1
      (W_eleven_le e) hmle
    linarith
  by_cases hb : b ≠ 2
  · have h := mul6_le
      (W_pos (by positivity)).le (W_pos (by positivity)).le (W_pos (by positivity)).le
      (W_pos (by positivity)).le (W_pos (by positivity)).le (W_pos hm).le
      (W_two_bounds a).1 ((W_three_bounds b).2 hb) (W_five_bounds c).1 (W_seven_bounds d).1
      (W_eleven_le e) hmle
    have hrew : W (2 ^ 4) * ((68 : ℚ) / 100 * W (3 ^ 2)) * W (5 ^ 1) * W (7 ^ 1) * W (11 ^ 1) * 1 =
        (68 : ℚ) / 100 * (W (2 ^ 4) * W (3 ^ 2) * W (5 ^ 1) * W (7 ^ 1) * W (11 ^ 1)) := by ring
    rw [hrew] at h
    exact le_trans h (mul_le_mul_of_nonneg_right (by norm_num) hW_pos.le)
  by_cases hc : c ≠ 1
  · have h := mul6_le
      (W_pos (by positivity)).le (W_pos (by positivity)).le (W_pos (by positivity)).le
      (W_pos (by positivity)).le (W_pos (by positivity)).le (W_pos hm).le
      (W_two_bounds a).1 (W_three_bounds b).1 ((W_five_bounds c).2 hc) (W_seven_bounds d).1
      (W_eleven_le e) hmle
    have hrew : W (2 ^ 4) * W (3 ^ 2) * ((68 : ℚ) / 100 * W (5 ^ 1)) * W (7 ^ 1) * W (11 ^ 1) * 1 =
        (68 : ℚ) / 100 * (W (2 ^ 4) * W (3 ^ 2) * W (5 ^ 1) * W (7 ^ 1) * W (11 ^ 1)) := by ring
    rw [hrew] at h
    exact le_trans h (mul_le_mul_of_nonneg_right (by norm_num) hW_pos.le)
  by_cases hd : d ≠ 1
  · have h := mul6_le
      (W_pos (by positivity)).le (W_pos (by positivity)).le (W_pos (by positivity)).le
      (W_pos (by positivity)).le (W_pos (by positivity)).le (W_pos hm).le
      (W_two_bounds a).1 (W_three_bounds b).1 (W_five_bounds c).1 ((W_seven_bounds d).2 hd)
      (W_eleven_le e) hmle
    have hrew : W (2 ^ 4) * W (3 ^ 2) * W (5 ^ 1) * ((68 : ℚ) / 100 * W (7 ^ 1)) * W (11 ^ 1) * 1 =
        (68 : ℚ) / 100 * (W (2 ^ 4) * W (3 ^ 2) * W (5 ^ 1) * W (7 ^ 1) * W (11 ^ 1)) := by ring
    rw [hrew] at h
    exact le_trans h (mul_le_mul_of_nonneg_right (by norm_num) hW_pos.le)
  exfalso
  have hb2 : b = 2 := by omega
  have hc1' : c = 1 := by omega
  have hd1' : d = 1 := by omega
  have ha34 : a = 3 ∨ a = 4 := by omega
  set K := 11 ^ e * m
  have hK_nd2 : ¬ 2 ∣ K := by
    intro hd2
    rcases Nat.prime_two.dvd_mul.mp hd2 with h11 | h2m
    · have h211 : 2 ∣ 11 := Nat.prime_two.dvd_of_dvd_pow h11
      omega
    · exact hm_nd2 h2m
  have hK_nd5 : ¬ 5 ∣ K := by
    intro hd5
    rcases Nat.prime_five.dvd_mul.mp hd5 with h11 | h5m
    · have h511 : 5 ∣ 11 := Nat.prime_five.dvd_of_dvd_pow h11
      omega
    · exact hm_nd5 h5m
  rw [hb2, hc1', hd1'] at hfac
  rcases ha34 with rfl | rfl
  · have hK45 : K = 4 ∨ K = 5 := by omega
    rcases hK45 with h4 | h5
    · rw [h4] at hK_nd2; exact hK_nd2 (by decide)
    · rw [h5] at hK_nd5; exact hK_nd5 (dvd_refl 5)
  · have hK2 : K = 2 := by omega
    rw [hK2] at hK_nd2; exact hK_nd2 (dvd_refl 2)

private lemma exp_rat_lt {k d : ℕ} {x : ℝ} (hd : d ≠ 0) (hx : 0 ≤ x)
    (test : (2718282 / 1000000 : ℝ) ^ k < x ^ d) : exp ((k : ℝ) / d) < x := by
  by_contra h
  push Not at h
  have hpow := pow_le_pow_left₀ hx h d
  rw [← exp_nat_mul] at hpow
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have ident : (d : ℝ) * ((k : ℝ) / d) = k := by field_simp
  rw [ident, show exp (k : ℝ) = exp 1 ^ k by simp] at hpow
  have he : exp 1 ≤ (2718282 / 1000000 : ℝ) := by linarith [exp_one_lt_d9]
  exact (not_lt_of_ge (hpow.trans (pow_le_pow_left₀ (exp_pos _).le he k))) test

private lemma exp_euler_gt : (1773 : ℝ) / 1000 < exp eulerMascheroniConstant := by
  have hr : (119 : ℚ) / 22 < harmonic 125 := by norm_num
  have hreal : (119 : ℝ) / 22 < (harmonic 125 : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hr
    push_cast at h
    exact h
  have hγ : (harmonic 125 : ℝ) - log 126 < eulerMascheroniConstant := by
    simpa only [eulerMascheroniSeq, Nat.cast_ofNat, show (125 : ℝ) + 1 = 126 by norm_num] using
      eulerMascheroniSeq_lt_eulerMascheroniConstant 125
  have he := exp_lt_exp.mpr ((sub_lt_sub_right hreal (log 126)).trans hγ)
  rw [exp_sub, exp_log (by norm_num : (0 : ℝ) < 126)] at he
  have hpow : ((1773 : ℝ) / 1000 * 126) ^ 22 < (exp ((119 : ℝ) / 22)) ^ 22 := by
    rw [← exp_nat_mul]
    have hmul : ((22 : ℕ) : ℝ) * ((119 : ℝ) / 22) = 119 := by norm_num
    rw [hmul, show exp (119 : ℝ) = exp 1 ^ 119 by simp]
    have he1 : (271828 / 100000 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    have hnum : ((1773 : ℝ) / 1000 * 126) ^ 22 < (271828 / 100000 : ℝ) ^ 119 := by norm_num
    exact lt_of_lt_of_le hnum (pow_le_pow_left₀ (by norm_num) he1 119)
  have hlt : (1773 : ℝ) / 1000 * 126 < exp ((119 : ℝ) / 22) := by
    by_contra h
    push Not at h
    have := pow_le_pow_left₀ (exp_pos _).le h 22
    linarith
  have hdiv : (1773 : ℝ) / 1000 < exp ((119 : ℝ) / 22) / 126 := by linarith
  linarith

private lemma interval_step {n lo hi n1 d1 n2 d2 : ℕ} {mult : ℝ}
    (hlo : lo ≤ n) (hhi : n ≤ hi) (hlo_pos : 0 < lo)
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hn1 : 0 < n1) (hn2 : 0 < n2)
    (hW : (W n : ℝ) ≤ mult * (W 55440 : ℝ))
    (heg : (1773 : ℝ) / 1000 < exp eulerMascheroniConstant)
    (he1 : (2718282 / 1000000 : ℝ) ^ n1 < (lo : ℝ) ^ d1)
    (he2 : (2718282 / 1000000 : ℝ) ^ n2 < ((n1 : ℝ) / d1) ^ d2)
    (hcmp : mult * (((1612 : ℝ) / 385) ^ 28 / 55440) * (hi : ℝ) <
      ((1773 : ℝ) / 1000 * ((n2 : ℝ) / d2)) ^ 28) :
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hlo_pos hlo)
  have hlo_r : (lo : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
  have hhi_r : (n : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  have hlog1 : (n1 : ℝ) / d1 < log (n : ℝ) := by
    have h1 : exp ((n1 : ℝ) / d1) < (lo : ℝ) := exp_rat_lt hd1 (by positivity) he1
    exact (lt_log_iff_exp_lt hn_pos).mpr (lt_of_lt_of_le h1 hlo_r)
  have hlog1_pos : (0 : ℝ) < log (n : ℝ) := by
    have : (0 : ℝ) < (n1 : ℝ) / d1 := div_pos (by exact_mod_cast hn1) (by exact_mod_cast Nat.pos_of_ne_zero hd1)
    linarith
  have hlog2 : (n2 : ℝ) / d2 < log (log (n : ℝ)) := by
    have h2 : exp ((n2 : ℝ) / d2) < (n1 : ℝ) / d1 := exp_rat_lt hd2 (by positivity) he2
    exact (lt_log_iff_exp_lt hlog1_pos).mpr (lt_trans h2 hlog1)
  have hn2_pos : (0 : ℝ) < (n2 : ℝ) / d2 :=
    div_pos (by exact_mod_cast hn2) (by exact_mod_cast Nat.pos_of_ne_zero hd2)
  have hrhs_lt : (1773 : ℝ) / 1000 * ((n2 : ℝ) / d2) < exp eulerMascheroniConstant * log (log (n : ℝ)) :=
    mul_lt_mul'' heg hlog2 (by norm_num) hn2_pos.le
  have hW55440_r : (W 55440 : ℝ) = ((1612 : ℝ) / 385) ^ 28 / 55440 := by
    rw [W_55440_val]; push_cast; ring
  have hWn_eq : ((σ 1 n : ℝ) / (n : ℝ)) ^ 28 = (W n : ℝ) * (n : ℝ) := by
    unfold W; push_cast; field_simp
  have hW5_nonneg : 0 ≤ mult * (W 55440 : ℝ) := by
    have hWpos : (0 : ℝ) ≤ (W n : ℝ) := by exact_mod_cast (W_pos (lt_of_lt_of_le hlo_pos hlo)).le
    linarith
  have hpow_lt : ((σ 1 n : ℝ) / (n : ℝ)) ^ 28 < (exp eulerMascheroniConstant * log (log (n : ℝ))) ^ 28 := by
    calc ((σ 1 n : ℝ) / (n : ℝ)) ^ 28
        = (W n : ℝ) * (n : ℝ) := hWn_eq
      _ ≤ (mult * (W 55440 : ℝ)) * (hi : ℝ) := mul_le_mul hW hhi_r hn_pos.le hW5_nonneg
      _ = mult * (((1612 : ℝ) / 385) ^ 28 / 55440) * (hi : ℝ) := by rw [hW55440_r]
      _ < ((1773 : ℝ) / 1000 * ((n2 : ℝ) / d2)) ^ 28 := hcmp
      _ < (exp eulerMascheroniConstant * log (log (n : ℝ))) ^ 28 :=
        pow_lt_pow_left₀ hrhs_lt (by positivity) (by decide)
  have hdiv_lt : (σ 1 n : ℝ) / (n : ℝ) < exp eulerMascheroniConstant * log (log (n : ℝ)) := by
    by_contra h
    push Not at h
    have hge := pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (le_trans hn2_pos.le hlog2.le)) h 28
    linarith
  have hmul := (div_lt_iff₀ hn_pos).mp hdiv_lt
  linarith

private lemma W_regime1_r {n : ℕ} (hlo : 5040 < n) (hhi : n < 10080) :
    (W n : ℝ) ≤ (68 : ℝ) / 100 * (W 55440 : ℝ) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (W_regime1 hlo hhi)
  push_cast at h
  exact h

private lemma W_regime2_r {n : ℕ} (hlo : 10080 ≤ n) (hhi : n < 15120) :
    (W n : ℝ) ≤ (79 : ℝ) / 100 * (W 55440 : ℝ) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (W_regime2 hlo hhi)
  push_cast at h
  exact h

private lemma solve_H2 (n : ℕ) (hlo : 5040 < n) (hhi : n < 131072) :
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n) := by
  have heg := exp_euler_gt
  by_cases h1 : n ≤ 5365
  · exact interval_step (lo := 5041) (hi := 5365) (n1 := 179) (d1 := 21) (n2 := 15) (d2 := 7)
      (mult := (68 : ℝ) / 100) (by omega) h1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (W_regime1_r hlo (by omega)) heg (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : n ≤ 5889
  · exact interval_step (lo := 5366) (hi := 5889) (n1 := 249) (d1 := 29) (n2 := 43) (d2 := 20)
      (mult := (68 : ℝ) / 100) (by omega) h2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (W_regime1_r hlo (by omega)) heg (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : n ≤ 6707
  · exact interval_step (lo := 5890) (hi := 6707) (n1 := 217) (d1 := 25) (n2 := 54) (d2 := 25)
      (mult := (68 : ℝ) / 100) (by omega) h3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (W_regime1_r hlo (by omega)) heg (by norm_num) (by norm_num) (by norm_num)
  by_cases h4 : n ≤ 8028
  · exact interval_step (lo := 6708) (hi := 8028) (n1 := 185) (d1 := 21) (n2 := 50) (d2 := 23)
      (mult := (68 : ℝ) / 100) (by omega) h4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (W_regime1_r hlo (by omega)) heg (by norm_num) (by norm_num) (by norm_num)
  by_cases h5 : n ≤ 10079
  · exact interval_step (lo := 8029) (hi := 10079) (n1 := 242) (d1 := 27) (n2 := 57) (d2 := 26)
      (mult := (68 : ℝ) / 100) (by omega) h5 (by decide) (by decide) (by decide) (by decide) (by decide)
      (W_regime1_r hlo (by omega)) heg (by norm_num) (by norm_num) (by norm_num)
  by_cases h6 : n ≤ 12239
  · exact interval_step (lo := 10080) (hi := 12239) (n1 := 212) (d1 := 23) (n2 := 71) (d2 := 32)
      (mult := (79 : ℝ) / 100) (by omega) h6 (by decide) (by decide) (by decide) (by decide) (by decide)
      (W_regime2_r (by omega) (by omega)) heg (by norm_num) (by norm_num) (by norm_num)
  by_cases h7 : n ≤ 15119
  · exact interval_step (lo := 12240) (hi := 15119) (n1 := 160) (d1 := 17) (n2 := 65) (d2 := 29)
      (mult := (79 : ℝ) / 100) (by omega) h7 (by decide) (by decide) (by decide) (by decide) (by decide)
      (W_regime2_r (by omega) (by omega)) heg (by norm_num) (by norm_num) (by norm_num)
  by_cases h8 : n ≤ 16840
  · exact interval_step (lo := 15120) (hi := 16840) (n1 := 202) (d1 := 21) (n2 := 43) (d2 := 19)
      (mult := 1) (by omega) h8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simpa using (by exact_mod_cast W_le_W_55440 (by omega) : (W n : ℝ) ≤ (W 55440 : ℝ)))
      heg (by norm_num) (by norm_num) (by norm_num)
  by_cases h9 : n ≤ 18952
  · exact interval_step (lo := 16841) (hi := 18952) (n1 := 107) (d1 := 11) (n2 := 25) (d2 := 11)
      (mult := 1) (by omega) h9 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simpa using (by exact_mod_cast W_le_W_55440 (by omega) : (W n : ℝ) ≤ (W 55440 : ℝ)))
      heg (by norm_num) (by norm_num) (by norm_num)
  by_cases h10 : n ≤ 22231
  · exact interval_step (lo := 18953) (hi := 22231) (n1 := 128) (d1 := 13) (n2 := 16) (d2 := 7)
      (mult := 1) (by omega) h10 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simpa using (by exact_mod_cast W_le_W_55440 (by omega) : (W n : ℝ) ≤ (W 55440 : ℝ)))
      heg (by norm_num) (by norm_num) (by norm_num)
  by_cases h11 : n ≤ 26468
  · exact interval_step (lo := 22232) (hi := 26468) (n1 := 10) (d1 := 1) (n2 := 23) (d2 := 10)
      (mult := 1) (by omega) h11 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simpa using (by exact_mod_cast W_le_W_55440 (by omega) : (W n : ℝ) ≤ (W 55440 : ℝ)))
      heg (by norm_num) (by norm_num) (by norm_num)
  by_cases h12 : n ≤ 33729
  · exact interval_step (lo := 26469) (hi := 33729) (n1 := 112) (d1 := 11) (n2 := 58) (d2 := 25)
      (mult := 1) (by omega) h12 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simpa using (by exact_mod_cast W_le_W_55440 (by omega) : (W n : ℝ) ≤ (W 55440 : ℝ)))
      heg (by norm_num) (by norm_num) (by norm_num)
  by_cases h13 : n ≤ 44860
  · exact interval_step (lo := 33730) (hi := 44860) (n1 := 198) (d1 := 19) (n2 := 75) (d2 := 32)
      (mult := 1) (by omega) h13 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simpa using (by exact_mod_cast W_le_W_55440 (by omega) : (W n : ℝ) ≤ (W 55440 : ℝ)))
      heg (by norm_num) (by norm_num) (by norm_num)
  by_cases h14 : n ≤ 61546
  · exact interval_step (lo := 44861) (hi := 61546) (n1 := 182) (d1 := 17) (n2 := 64) (d2 := 27)
      (mult := 1) (by omega) h14 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simpa using (by exact_mod_cast W_le_W_55440 (by omega) : (W n : ℝ) ≤ (W 55440 : ℝ)))
      heg (by norm_num) (by norm_num) (by norm_num)
  by_cases h15 : n ≤ 81192
  · exact interval_step (lo := 61547) (hi := 81192) (n1 := 11) (d1 := 1) (n2 := 79) (d2 := 33)
      (mult := 1) (by omega) h15 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simpa using (by exact_mod_cast W_le_W_55440 (by omega) : (W n : ℝ) ≤ (W 55440 : ℝ)))
      heg (by norm_num) (by norm_num) (by norm_num)
  by_cases h16 : n ≤ 115471
  · exact interval_step (lo := 81193) (hi := 115471) (n1 := 113) (d1 := 10) (n2 := 80) (d2 := 33)
      (mult := 1) (by omega) h16 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simpa using (by exact_mod_cast W_le_W_55440 (by omega) : (W n : ℝ) ≤ (W 55440 : ℝ)))
      heg (by norm_num) (by norm_num) (by norm_num)
  · exact interval_step (lo := 115472) (hi := 131071) (n1 := 233) (d1 := 20) (n2 := 27) (d2 := 11)
      (mult := 1) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simpa using (by exact_mod_cast W_le_W_55440 (by omega) : (W n : ℝ) ≤ (W 55440 : ℝ)))
      heg (by norm_num) (by norm_num) (by norm_num)

end OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R2.ProofH2

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R2.H2 := by
  intro n hlo hhi _
  exact OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R2.ProofH2.solve_H2 n hlo hhi
