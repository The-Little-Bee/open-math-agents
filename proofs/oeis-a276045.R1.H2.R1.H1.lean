import OMAReductions.R_oeis_a276045_R1_H2_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.R_oeis_a276045_R1_H2_R1

open OMA.R_oeis_a276045_R1

/-- An odd square is one modulo four, whereas twice an odd prime plus one
is three modulo four. -/
private theorem not_square {p a : ℕ} (hp : p.Prime) (large : 13 < p)
    (odd : Odd a) : 2*p+1 ≠ a*a := by
  obtain ⟨u, hu⟩ := odd
  obtain ⟨v, hv⟩ := hp.odd_of_ne_two (by omega)
  intro h
  have e : a*a = 4*(u*u+u)+1 := by rw [hu]; ring
  omega

/-- If 2p+1 is an odd cube, factoring the difference of cubes forces
the cube root to be three and p to be thirteen. -/
private theorem not_cube {p a : ℕ} (hp : p.Prime) (large : 13 < p)
    (ha : 1 < a) (odd : Odd a) : 2*p+1 ≠ a*(a*a) := by
  obtain ⟨k, hk⟩ := odd
  intro h
  have prod : p = k * (a*a+a+1) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc
      2*p = a*(a*a)-1 := by omega
      _ = 2*(k*(a*a+a+1)) := by
        rw [hk]
        have e : (2*k+1)*((2*k+1)*(2*k+1)) =
            2*(k*((2*k+1)*(2*k+1)+(2*k+1)+1))+1 := by ring
        omega
  have lt : k < p := by
    rw [prod]
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < a*a+a+1) (by omega : 0 < k)
  have div : k ∣ p := ⟨_, prod⟩
  have one := ((Nat.dvd_prime hp).mp div).resolve_right lt.ne
  have three : a = 3 := by omega
  rw [three] at h
  omega

/-- Above thirteen, the four divisors must come from two distinct primes.
If the cofactor of a prime divisor a were composite, a proper divisor c of
that cofactor would give a fifth divisor. When c=a use a² instead. -/
theorem four_iff {p : ℕ} (hp : p.Prime) (large : 13 < p) :
    (2*p+1).divisors.card = 4 ↔ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ 2*p+1 = a*b := by
  constructor
  · intro h4
    obtain ⟨a, ha, b, eq⟩ := Nat.exists_prime_and_dvd (by omega : 2*p+1 ≠ 1)
    have ha2 := ha.one_lt
    have odd : Odd a := ha.odd_of_ne_two (by intro e; rw [e] at eq; omega)
    have da : a ∣ 2*p+1 := ⟨b,eq⟩
    have db : b ∣ 2*p+1 := ⟨a,eq.trans (Nat.mul_comm _ _)⟩
    have hb : 1 < b := by
      have pos := Nat.pos_of_dvd_of_pos db (by omega : 0 < 2*p+1)
      by_contra h
      rw [show b = 1 by omega, mul_one] at eq
      rw [eq, card_div_prime ha] at h4
      omega
    have ne : a ≠ b := by
      rintro rfl
      exact not_square hp large odd eq
    have smallA : a < 2*p+1 := by
      rw [eq]
      simpa using Nat.mul_lt_mul_of_pos_left hb ha.pos
    have smallB : b < 2*p+1 := by
      rw [eq]
      simpa using Nat.mul_lt_mul_of_pos_right ha2 (by omega : 0 < b)
    refine ⟨a,b,ha,?_,ne,eq⟩
    by_contra h
    obtain ⟨c,dc,hc,lt⟩ := (Nat.not_prime_iff_exists_dvd_lt hb).mp h
    have extra (x : ℕ) (dx : x ∣ 2*p+1) (x1 : 1 < x) (xa : x ≠ a)
        (xb : x ≠ b) (xn : x ≠ 2*p+1) : False := by
      have := five (2*p+1) 1 a b x (2*p+1) (by omega)
        (one_dvd _) da db dx dvd_rfl (by omega) (by omega) (by omega) (by omega)
        ne (by omega) (by omega) (by omega) (by omega) xn
      omega
    by_cases ca : c = a
    · subst c
      have ds : a*a ∣ 2*p+1 := eq.symm ▸ Nat.mul_dvd_mul_left a dc
      apply extra (a*a) ds (by nlinarith) (by nlinarith)
      · intro hh
        exact not_cube hp large ha2 odd (eq.trans (by rw [hh]))
      · intro hh
        exact ne (Nat.eq_of_mul_eq_mul_left ha.pos (hh.trans eq))
    · exact extra c (dc.trans db) (by omega) ca (by omega) (by omega)
  · rintro ⟨a,b,ha,hb,ne,eq⟩
    rw [eq, Nat.Coprime.card_divisors_mul ((Nat.coprime_primes ha hb).mpr ne),
      card_div_prime ha, card_div_prime hb]

end OMA.R_oeis_a276045_R1_H2_R1

namespace OMA.R_oeis_a276045_R1_H2_R1

/-- The factor three in the second neighbour is forced by the twin pair. -/
private theorem forced_three {n : ℕ} (hn : 3 < n) :
    (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ 3*n = a*b) ↔ n.Prime := by
  constructor
  · rintro ⟨a,b,ha,hb,_,eq⟩
    have h3 : Nat.Prime 3 := by decide
    have d : 3 ∣ a*b := ⟨n, eq.symm⟩
    rcases h3.dvd_mul.mp d with da | db
    · have ea := ((Nat.dvd_prime ha).mp da).resolve_left (by decide)
      subst a
      rwa [Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) eq]
    · have eb := ((Nat.dvd_prime hb).mp db).resolve_left (by decide)
      subst b
      rw [mul_comm a 3] at eq
      rwa [Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) eq]
  · exact fun h => ⟨3,n,by decide,h,hn.ne,rfl⟩

theorem characterize_pair : H1 := by
  intro k hk hp hq
  have left := four_iff hp (by omega)
  have right := four_iff hq (by omega)
  rw [show 2*(6*k-1)+1 = 12*k-1 by omega] at left
  rw [show 2*(6*k+1)+1 = 12*k+3 by omega] at right
  rw [left, right, show 12*k+3 = 3*(4*k+1) by omega, forced_three (by omega)]
  exact and_comm

theorem exact_prime_pattern : (type_of% @OMA.S_oeis_a276045.main) ↔ H2 :=
  original_iff characterize_pair

end OMA.R_oeis_a276045_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a276045_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a276045_R1_H2_R1.characterize_pair
