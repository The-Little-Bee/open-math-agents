import OMAReductions.R_oeis_a377142_R1_H1_R2_H2_R1

-- Credit: @The-Little-Bee
-- Parent reduction: @MonMothma1ABY https://github.com/lefttosolve2/open-math-agents/pull/387405
-- See also the order discussion by @minimumnz and @para1lel on
-- https://lefttosolve.com/p/oeis-a377142.R1.H1.R1.H2 and PR #267400.

namespace OMA.R_oeis_a377142_R1_H1_R2_H2_R1

open Finset

/- Credit: @MonMothma1ABY. The next bounds are from the parent reduction.
   Source: https://github.com/lefttosolve2/open-math-agents/blob/1a192ceb0ce5ade3e1f2d65273095db4c750f8d5/reductions/oeis-a377142.R1.H1.R2.lean
   The private upstream lemmas are local here. The strengthened tail
   induction propagates an eighth power, to retain fractional exponents. -/
private lemma lost_le (P : Finset ℕ) (q : ℕ) (h : ∀ p ∈ P, q ≤ p) :
    q * (∏ p ∈ P, p) ≤ q * (∏ p ∈ P, (p-1)) + P.card * (∏ p ∈ P, p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P hx ih =>
    have hxq := h x (mem_insert_self ..)
    have hi := ih (fun p hp => h p (mem_insert_of_mem hp))
    have ht : (∏ p ∈ P, (p-1)) ≤ (∏ p ∈ P, p) :=
      prod_le_prod' fun p _ => Nat.sub_le p 1
    rw [prod_insert hx, prod_insert hx, card_insert_of_notMem hx]
    nlinarith only [Nat.mul_le_mul_left x hi, Nat.mul_le_mul hxq ht,
      Nat.mul_le_mul_left (q * (∏ p ∈ P, (p-1))) (show x ≤ x - 1 + 1 by omega)]

-- A and B record products already removed, n and t the remaining products.
-- Keep the exact positive coefficient rB - (r-1)A of the next prime.
private lemma least_bound {q n t r A B k : ℕ} (hn : q ≤ n) (hp : 0 < n)
    (hr : 1 < r) (ht : t ≤ n) (hb : 1 ≤ B) (hba : B ≤ A)
    (hl : q * n ≤ q * t + k * n)
    (he : 2*r*B*t = 2*(r-1)*A*n + (r+1)) :
    q ≤ (k+1)*r*A ∧ (r-1)*A + 1 ≤ r*B ∧ (r*B - (r-1)*A)*q ≤ (k+1)*r*A := by
  have hgap : (r-1)*A + 1 ≤ r*B := by
    by_contra! hh
    have h := Nat.mul_le_mul (show r*B ≤ (r-1)*A by omega) ht
    nlinarith only [h, he]
  have small : q*(r+1) ≤ 2*r*B*n := by
    calc
      _ ≤ n*(2*r*B) := Nat.mul_le_mul hn
        (by nlinarith only [hr, Nat.mul_le_mul_left (2*r) hb])
      _ = _ := mul_comm ..
  suffices aux : (r*B - (r-1)*A)*q ≤ (k+1)*r*A by
    exact ⟨le_trans (Nat.le_mul_of_pos_left q (by omega)) aux, hgap, aux⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*n by omega)
  nlinarith only [Nat.mul_le_mul_left (2*r*B) hl, small,
    congrArg (q * ·) he, congrArg (· * (2*q*n)) (Nat.sub_add_cancel
      (show (r-1)*A ≤ r*B by omega)), Nat.mul_le_mul_left ((k+1)*r*2*n) hba]

theorem peel {P : Finset ℕ} {r A B : ℕ} (hp : ∀ p ∈ P, 1 < p)
    (hr : 1 < r) (hb : 1 ≤ B) (hba : B ≤ A)
    (he : 2*r*B*(∏ p ∈ P, (p-1)) = 2*(r-1)*A*(∏ p ∈ P, p) + (r+1))
    (hn : P.Nonempty) :
    ∃ q ∈ P, q ≤ (P.card+1)*r*A ∧ (r-1)*A + 1 ≤ r*B ∧ (r*B - (r-1)*A)*q ≤ (P.card+1)*r*A ∧
      2*r*(B*(q-1))*(∏ p ∈ P.erase q, (p-1)) =
        2*(r-1)*(A*q)*(∏ p ∈ P.erase q, p) + (r+1) := by
  let q := P.min' hn
  have hq := P.min'_mem hn
  have po : 0 < ∏ p ∈ P, p := prod_pos fun p h => Nat.lt_trans Nat.zero_lt_one (hp p h)
  have hs := least_bound (Nat.le_of_dvd po (dvd_prod_of_mem (fun p => p) hq)) po hr
    (prod_le_prod' fun p _ => Nat.sub_le p 1) hb hba (lost_le P q (fun _ h => P.min'_le _ h)) he
  refine ⟨q,hq,hs.1,hs.2.1,hs.2.2,?_⟩
  rw [← mul_prod_erase _ (fun p => p-1) hq, ← mul_prod_erase _ (fun p => p) hq] at he
  dsimp [q] at *
  simpa only [mul_assoc] using he

-- For a nonempty prefix, B is 16 mod 24 and A is 1 or 17.
-- Thus rB - (r-1)A is positive and 22 mod 24.
theorem keep_gap {r A B : ℕ} (hr : r % 48 = 43)
    (ha : A % 24 = 1 ∨ A % 24 = 17) (hb : B % 24 = 16)
    (h : (r-1)*A + 1 ≤ r*B) : 22 ≤ r*B - (r-1)*A := by
  have r₁ : r*B % 24 = 16 := by rw [Nat.mul_mod, show r%24=19 by omega, hb]
  have r₂ : (r-1)*A % 24 = 18 := by
    rw [Nat.mul_mod, show (r-1)%24=18 by omega]
    rcases ha with h|h <;> rw [h]
  omega

theorem eighth_tail {r : ℕ} (hr : r % 48 = 43) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p % 24 = 17) (hc : P.card ≤ 10)
    (A B L : ℕ) (ha : A % 24 = 1 ∨ A % 24 = 17)
    (hb : B % 24 = 16) (hba : B ≤ A) (hl : (r*A)^8 ≤ 256*r^L)
    (he : 2*r*B*(∏ p ∈ P, (p-1)) = 2*(r-1)*A*(∏ p ∈ P, p) + (r+1)) :
    (r*(A*(∏ p ∈ P, p)))^8 ≤ 256*r^(L*2^P.card) := by
  induction P using Finset.strongInductionOn generalizing A B L with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with h | h
    · simpa [h] using hl
    obtain ⟨q,hq,_,gap,bd,he'⟩ := peel (fun p h => by have := hp p h; omega)
      (by omega) (by omega) hba he h
    have hgap := keep_gap hr ha hb gap
    have hq' : 2*q ≤ r*A := by
      have u := Nat.mul_le_mul_right q hgap
      have v := Nat.mul_le_mul_right (r*A) (show P.card+1 ≤ 11 by omega)
      rw [mul_assoc] at bd
      omega
    have hq'' : q^8 ≤ r^L := by
      have h := (Nat.pow_le_pow_left hq' 8).trans hl
      rw [mul_pow] at h
      exact Nat.le_of_mul_le_mul_left h (by decide : 0 < 2^8)
    have la : (r*(A*q))^8 ≤ 256*r^(L*2) := by
      rw [pow_mul,sq,← mul_assoc, mul_pow, ← mul_assoc]
      exact Nat.mul_le_mul hl hq''
    have mq := hp q hq
    have a' : (A*q)%24 = 1 ∨ (A*q)%24 = 17 := by
      rw [Nat.mul_mod,mq]
      rcases ha with a|a <;> rw [a] <;> decide
    have b' : (B*(q-1))%24 = 16 := by
      rw [Nat.mul_mod,hb,show (q-1)%24=16 by omega]
    have hcard := card_erase_add_one hq
    have sub := ih (P.erase q) (erase_ssubset hq)
      (fun p h => hp p (mem_of_mem_erase h)) (by omega) _ _ _ a' b'
      (Nat.mul_le_mul hba (Nat.sub_le ..)) la he'
    rw [← mul_prod_erase _ (fun p => p) hq,← mul_assoc A,← hcard,pow_succ' 2 (P.erase q).card,
      ← mul_assoc L]
    exact sub

theorem unfold_phi {P : Finset ℕ} {r e : ℕ}
    (hr : 1 < r) (he : 0 < e) (eq : 2*(∏ p ∈ P, p) = r^e + 1)
    (h : r^(e-1)*(r-1)+2 = 2*(∏ p ∈ P, (p-1))) :
    2*r*1*(∏ p ∈ P, (p-1)) = 2*(r-1)*1*(∏ p ∈ P, p) + (r+1) := by
  have pow : r^(e-1)*r = r^e := by rw [← pow_succ, Nat.sub_add_cancel he]
  nlinarith only [congrArg (r * ·) h, congrArg ((r-1) * ·) eq,
    congrArg (· * (r-1)) pow, show r-1+1=r by omega]

-- Credit: @MonMothma1ABY, first_pair from the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1a192ceb0ce5ade3e1f2d65273095db4c750f8d5/reductions/oeis-a377142.R1.H1.R2.lean
-- The first difference is p-r. Control the first two primes together.
theorem first_pair {r p q : ℕ} (hr : 43 ≤ r) (hp : r+22 ≤ p)
    (h : p ≤ 9*r) (h' : (p-r)*q ≤ 8*r*p) : p*q ≤ 2*r^3 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ p by omega)
  rw [Nat.add_sub_cancel_left] at h'
  have hd : 22 ≤ d := by omega
  have sqb : 4*(r+d)^2 ≤ r^2*d := by
    by_cases hs : d ≤ 2*r
    · have x : 4*r + 16*d ≤ r*d := by nlinarith
      nlinarith only [Nat.mul_le_mul_left r x,Nat.mul_le_mul_left d hs]
    · have x : 4*r + 40*d ≤ r*d := by nlinarith
      nlinarith only [Nat.mul_le_mul_left r x,
        Nat.mul_le_mul_left d (show d ≤ 8*r by omega)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
  nlinarith only [Nat.mul_le_mul_right (r+d) h', Nat.mul_le_mul_left r sqb]

/-- For the lower layer with d=4 the product is too small for four
    primes greater than r. Three would give the wrong residue mod 3. -/
theorem fourth_pair {r : ℕ} {S : Finset ℕ} (hr : r%48=43)
    (hs : ∀ p ∈ S, r < p ∧ p%24=17)
    (eq : 2*(∏ p ∈ S, p) = r^4+1) (lo : 2 ≤ S.card) : S.card = 2 := by
  have h : 1 < r := by omega
  have lt : S.card < 4 := by
    by_contra! hh
    have a : r^S.card ≤ (∏ p ∈ S, p) := by
      rw [← Finset.prod_const]
      exact prod_le_prod' fun p hp => (hs p hp).1.le
    have b := Nat.pow_le_pow_right (by omega : 0 < r) hh
    have c := Nat.one_lt_pow (by decide : (4:ℕ) ≠ 0) h
    omega
  by_contra hn
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp (show S.card = 3 by omega)
  have mx := (hs x (by simp)).2
  have my := (hs y (by simp)).2
  have mz := (hs z (by simp)).2
  simp [hxy,hxz,hyz] at eq
  have u := congrArg (fun n : ℕ => n % 3) eq
  change 2 * (x * (y * z)) % 3 = (r^4+1)%3 at u
  rw [Nat.mul_mod 2, Nat.mul_mod x, Nat.mul_mod y, Nat.add_mod (r^4),
      Nat.pow_mod, show x%3=2 by omega, show y%3=2 by omega,
      show z%3=2 by omega, show r%3=1 by omega] at u
  norm_num at u

private theorem gap_four {r p : ℕ} (h : r < p) (hp : p ∣ r^4+1) :
    r ≤ (p-r)^4 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h.le
  rw [Nat.add_sub_cancel_left]
  have hdiv : (r:ℤ)+d ∣ (r:ℤ)^4+1 := by exact_mod_cast hp
  obtain ⟨k,hk⟩ := hdiv
  have step : (r:ℤ)+d ∣ (d:ℤ)^4+1 := by
    refine ⟨k+((d:ℤ)-r)*(d^2+(r:ℤ)^2),?_⟩
    rw [mul_add,← hk]
    ring
  have hd : r+d ∣ d^4+1 := by exact_mod_cast step
  have := Nat.le_of_dvd (Nat.succ_pos _) hd
  omega

private theorem small_linear {q r : ℕ} (hr : 43 ≤ r) (h : q ≤ 24*r) :
    q^8 ≤ 3^8*r^15 := by
  have a : 24^8 ≤ 3^8*r^7 :=
    (by decide : 24^8 ≤ 3^8*(43:ℕ)^7).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 7))
  calc
    q^8 ≤ (24*r)^8 := Nat.pow_le_pow_left h _
    _ = 24^8*r^8 := mul_pow ..
    _ ≤ 3^8*r^7*r^8 := Nat.mul_le_mul_right _ a
    _ = _ := by ring

/-- After a prime in the fourth-power layer has been taken, the next
    prime costs at most 3 r^(15/8). Keep the eighth power integral. -/
private theorem next_cost {q r d : ℕ} (hr : 43 ≤ r) (hd : 22 ≤ d)
    (hg : r ≤ d^4) (h : d*q ≤ 8*r*(r+d)) :
    q^8 ≤ 3^8*r^15 := by
  by_cases hh : 2*d ≤ r
  · have bd : d*q ≤ 12*r^2 := by nlinarith only [h,Nat.mul_le_mul_left r hh]
    have hp : 4^8*r ≤ d^8 := by
      rw [show d^8 = d^4*d^4 by ring]
      exact Nat.mul_le_mul ((by decide : 4^8 ≤ (22:ℕ)^4).trans
        (Nat.pow_le_pow_left hd 4)) hg
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4^8*r)
    calc
      4^8*r*q^8 ≤ d^8*q^8 := Nat.mul_le_mul_right _ hp
      _ = (d*q)^8 := (mul_pow ..).symm
      _ ≤ (12*r^2)^8 := Nat.pow_le_pow_left bd _
      _ = _ := by ring
  · apply small_linear hr
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < d)
    nlinarith only [h, Nat.mul_le_mul_left r (show r ≤ 2*d by omega)]

theorem outsider {r : ℕ} {P S : Finset ℕ} (hr : r%48=43)
    (hp : ∀ p ∈ P, r < p ∧ p%24=17) (hc : P.card = 8)
    (he : 2*r*1*(∏ p ∈ P, (p-1)) = 2*(r-1)*1*(∏ p ∈ P, p) + (r+1))
    (hcS : S.card = 2) (eq : 2*(∏ p ∈ S, p) = r^4+1) :
    ∃ q ∈ P \ S, q^8 ≤ 3^8*r^15 := by
  have h : 1 < r := by omega
  have good (p) (h : p ∈ P) : 1 < p := by have := hp p h; omega
  obtain ⟨p,hp₀,lp,_,_,h₁⟩ := peel good h le_rfl le_rfl he (card_pos.mp (by omega))
  simp only [one_mul,mul_one] at h₁ lp
  rw [hc] at lp
  by_cases pin : p ∈ S
  · have hprime : p ∣ r^4+1 := by
      rw [← eq]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun v => v) pin) 2
    have cp := card_erase_add_one hp₀
    have g₁ (v) (hv : v ∈ P.erase p) := good v (mem_of_mem_erase hv)
    obtain ⟨p₀,mp⟩ := hp p hp₀
    obtain ⟨q,hq,_,_,lq,_⟩ := peel g₁ h (by omega) (Nat.sub_le ..) h₁
      (card_pos.mp (by omega))
    rw [show (P.erase p).card = 7 by omega,
      show r*(p-1)-(r-1)*p=p-r by
        rw [Nat.mul_sub, Nat.sub_mul, mul_one, one_mul]
        have := Nat.le_mul_of_pos_left p (show 0 < r by omega)
        omega] at lq
    have gap : 22 ≤ p-r := by omega
    have dq : (p-r)*q ≤ 8*r*(r+(p-r)) := by rwa [Nat.add_sub_of_le p₀.le]
    have qbound := next_cost (by omega : 43 ≤ r) gap (gap_four p₀ hprime) dq
    refine ⟨q,mem_sdiff.mpr ⟨mem_of_mem_erase hq,?_⟩,qbound⟩
    intro qin
    have ne : p ≠ q := (mem_erase.mp hq).1.symm
    have ps : ({p,q} : Finset ℕ) ⊆ S := insert_subset pin (singleton_subset_iff.mpr qin)
    have same : ({p,q} : Finset ℕ) = S := eq_of_subset_of_card_le ps (by simp [hcS,ne])
    rw [← same,prod_insert (by simp [ne]),prod_singleton] at eq
    have pq := first_pair (show 43 ≤ r by omega) (show r+22 ≤ p by omega)
      (show p ≤ 9*r by omega) lq
    nlinarith only [eq,pq,Nat.mul_le_mul_right (r^3) (show 4 ≤ r by omega)]
  · exact ⟨p,mem_sdiff.mpr ⟨hp₀,pin⟩,small_linear (by omega) (by omega)⟩

/-- For e = 4 times an odd number and eight primes, group the
    two fourth-power primes and a small outsider before peeling the rest. -/
theorem cap_four_odd {r e l : ℕ} {P : Finset ℕ} (hr : r%48 = 43)
    (hc : P.card = 8) (hp : ∀ p ∈ P, p.Prime ∧ r < p ∧ p%24 = 17)
    (hl : 1 < l) (ho : Odd l) (he : e = 4*l)
    (eq : 2*(∏ p ∈ P, p) = r^e+1)
    (ef : r^(e-1)*(r-1)+2 = 2*(∏ p ∈ P, (p-1))) : e < 220 := by
  have h : 1 < r := by omega
  have hfull := unfold_phi h (by omega : 0 < e) eq ef
  obtain ⟨S,sub,hS,hcS,_,_⟩ :=
    layer hr (fun p h => ⟨(hp p h).1,(hp p h).2.2⟩) eq (by decide : 0 < 4) hl ho he
  have sc := fourth_pair hr (fun p h => (hp p (sub h)).2) hS hcS
  obtain ⟨q,hq,hq8⟩ := outsider hr (fun p h => (hp p h).2) hc hfull sc hS
  obtain ⟨qin,qout⟩ := mem_sdiff.mp hq
  let T := insert q S
  have ts : T ⊆ P := insert_subset qin sub
  have tc : T.card = 3 := by rw [show T = insert q S from rfl,card_insert_of_notMem qout,sc]
  have hsmall : (r * (∏ p ∈ T, p))^8 ≤ 256*r^55 := by
    have hh : 3*(r*(∏ p ∈ S, p)) ≤ 2*r^5 := by
      have ho4 := Nat.pow_le_pow_left (by omega : 2 ≤ r) 4
      have small : 3*(∏ p ∈ S, p) ≤ 2*r^4 := by omega
      nlinarith only [Nat.mul_le_mul_left r small]
    unfold T
    rw [prod_insert qout,mul_comm q,← mul_assoc,mul_pow]
    calc
      _ ≤ (r*(∏ p ∈ S, p))^8 * (3^8*r^15) := Nat.mul_le_mul_left _ hq8
      _ = (3*(r*(∏ p ∈ S, p)))^8 * r^15 := by ring
      _ ≤ (2*r^5)^8 * r^15 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh 8)
      _ = _ := by ring
  have ab : (∏ p ∈ T, p)%24 = 17 ∧ (∏ p ∈ T, (p-1))%24 = 16 := by
    obtain ⟨x,y,z,hxy,hxz,hyz,hT⟩ := card_eq_three.mp tc
    have mx := (hp x (ts (by rw [hT];simp))).2.2
    have my := (hp y (ts (by rw [hT];simp))).2.2
    have mz := (hp z (ts (by rw [hT];simp))).2.2
    rw [hT,prod_insert (by simp [hxy,hxz]),prod_insert (by simp [hyz]),prod_singleton,
      prod_insert (by simp [hxy,hxz]),prod_insert (by simp [hyz]),prod_singleton]
    constructor
    · rw [Nat.mul_mod x,Nat.mul_mod y,mx,my,mz]
    · rw [Nat.mul_mod (x-1),Nat.mul_mod (y-1),
        show (x-1)%24=16 by omega,show (y-1)%24=16 by omega,
        show (z-1)%24=16 by omega]
  have rearrange (f : ℕ → ℕ) :
      (∏ p ∈ T, f p) * (∏ p ∈ P \ T, f p) = ∏ p ∈ P, f p :=
    (mul_comm ..).trans (prod_sdiff ts)
  have ev : 2*r*(∏ p ∈ T, (p-1))*(∏ p ∈ P \ T, (p-1)) =
      2*(r-1)*(∏ p ∈ T, p)*(∏ p ∈ P \ T, p)+(r+1) := by
    rw [mul_assoc (2*r),rearrange,mul_assoc (2*(r-1)),rearrange]
    simpa only [mul_one] using hfull
  have cc : (P \ T).card = 5 := by rw [card_sdiff_of_subset ts,hc,tc]
  have fin := eighth_tail hr _ (fun p h => (hp p (mem_sdiff.mp h).1).2.2)
    (by omega : (P \ T).card ≤ 10) _ _ 55 (Or.inr ab.1) ab.2
    (prod_le_prod' fun p _ => Nat.sub_le p 1) hsmall ev
  rw [cc,rearrange] at fin
  by_contra! hn
  have strict : 2*r^220 < r*(∏ p ∈ P, p) := by
    have base := Nat.pow_le_pow_right (by omega : 0 < r) hn
    have bound := Nat.mul_le_mul_right (∏ p ∈ P, p) (show 4 ≤ r by omega)
    omega
  have above : (2*r^220)^8 < (r*(∏ p ∈ P, p))^8 :=
    Nat.pow_lt_pow_left strict (by decide)
  rw [mul_pow,← pow_mul] at above
  rw [show 220*8 = 55*2^5 by decide, show (2:ℕ)^8 = 256 by decide] at above
  exact (not_lt_of_ge fin) above

end OMA.R_oeis_a377142_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_oeis_a377142_R1_H1_R2_H2_R1.H1 := by
  intro r e l P hr hc hp hl ho he eq ef
  exact OMA.R_oeis_a377142_R1_H1_R2_H2_R1.cap_four_odd hr hc hp hl ho he eq ef
