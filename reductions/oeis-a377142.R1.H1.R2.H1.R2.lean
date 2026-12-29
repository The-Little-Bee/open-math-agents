import OMAReductions.R_oeis_a377142_R1_H1_R2

-- Credit: @The-Little-Bee
-- Parent reduction: @MonMothma1ABY https://github.com/lefttosolve2/open-math-agents/pull/387405
-- See also the order discussion by @minimumnz and @para1lel on
-- https://lefttosolve.com/p/oeis-a377142.R1.H1.R1.H2 and PR #267400.

namespace OMA.R_oeis_a377142_R1_H1_R2_H1_R2

open Finset

-- The odd-square and e=4*l arguments are reused from our #401874.
-- https://github.com/lefttosolve2/open-math-agents/pull/401874
-- This independent split imports only the merged parent #387405.

private theorem two_le {S : Finset ℕ} (hp : ∀ p ∈ S, p % 3 = 2)
    (hgt : 1 < ∏ p ∈ S, p) (hm : (∏ p ∈ S, p) % 3 = 1) : 2 ≤ S.card := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h] at hgt
  have hpos := card_pos.mpr h
  by_contra! hn
  obtain ⟨p, heq⟩ := card_eq_one.mp (show S.card = 1 by omega)
  subst S
  have H := hp p (mem_singleton_self p)
  simp at hm
  omega

theorem layer {r e d l : ℕ} {P : Finset ℕ} (hr : r % 48 = 43)
    (hp : ∀ p ∈ P, p.Prime ∧ p % 24 = 17)
    (eq : 2*(∏ p ∈ P, p) = r^e+1)
    (hd : 0 < d) (hl : 1 < l) (ho : Odd l) (he : e = d*l) :
    ∃ S ⊆ P, 2*(∏ p ∈ S, p) = r^d+1 ∧ 2 ≤ S.card ∧ 2 ≤ (P \ S).card ∧
      ∀ p ∈ P \ S, ¬ p ∣ r^d+1 := by
  have h1 : 1 < r := by omega
  have h2 : r^d % 2 = 1 := by
    rw [Nat.pow_mod, show r % 2 = 1 by omega, one_pow]; decide
  have h3 (n : ℕ) : r^n % 3 = 1 := by
    rw [Nat.pow_mod, show r % 3 = 1 by omega, one_pow]; decide
  let w := (r^d+1)/2
  have hw : 2*w = r^d+1 := by unfold w; omega
  have hv : w ∣ ∏ p ∈ P, p := by
    apply (Nat.mul_dvd_mul_iff_left (show 0 < 2 by decide)).mp
    rw [hw,eq,he,pow_mul]
    simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (r^d) 1
  let S := P.filter (fun p => p ∣ w)
  have sub : S ⊆ P := filter_subset ..
  have ha : (∏ p ∈ S, p) = w := by
    apply Nat.dvd_antisymm
    · exact prod_primes_dvd _ (fun p h => (hp p (sub h)).1.prime)
        (fun p h => (mem_filter.mp h).2)
    · have cop : w.Coprime (∏ p ∈ P \ S, p) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro p h
        obtain ⟨hP,hs⟩ := mem_sdiff.mp h
        exact ((hp p hP).1.coprime_iff_not_dvd.mpr
          (fun hdiv => hs (mem_filter.mpr ⟨hP,hdiv⟩))).symm
      rw [← prod_sdiff sub] at hv
      exact cop.dvd_of_dvd_mul_left hv
  have small : 2*(∏ p ∈ S, p) = r^d+1 := by rw [ha,hw]
  have big : (r^d+1)*(∏ p ∈ P \ S, p) = r^e+1 := by
    rw [← small,mul_assoc,mul_comm (∏ p ∈ S, p),prod_sdiff sub,eq]
  have more : r^d < r^e := (Nat.pow_lt_pow_iff_right h1).mpr
    (by rw [he]; exact lt_mul_of_one_lt_right hd hl)
  have hres (p) (h : p ∈ P) : p%3=2 := by have := (hp p h).2; omega
  refine ⟨S,sub,small,two_le (fun p h => hres p (sub h)) ?_ ?_,
    two_le (fun p h => hres p (mem_sdiff.mp h).1) ?_ ?_,?_⟩
  · have := Nat.one_lt_pow hd.ne' h1
    omega
  · have := h3 d
    omega
  · by_contra! h
    have := Nat.mul_le_mul_left (r^d+1) h
    omega
  · have hm := congrArg (fun n => n % 3) big
    rw [Nat.mul_mod, show (r^d+1)%3=2 by have := h3 d; omega,
      show (r^e+1)%3=2 by have := h3 e; omega] at hm
    omega
  · intro p h hdiv
    obtain ⟨hP,hs⟩ := mem_sdiff.mp h
    rw [← hw] at hdiv
    rcases (hp p hP).1.dvd_mul.mp hdiv with H | H
    · have := Nat.le_of_dvd (by decide : 0 < 2) H
      have := (hp p hP).2
      omega
    · exact hs (mem_filter.mpr ⟨hP,H⟩)

/-- Every prime outside the lower layer contributes the complete l-power
    in e. Using the complementary factor of the order avoids division in
    the exponent, even when l occurs more than once. -/
theorem outer_order {p r d e l b : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (he : e = d*l) (he0 : 0 < e) (hl : l.Prime)
    (hb : l^b ∣ e) (h : p ∣ r^e+1) (hs : ¬ p ∣ r^d+1) :
    l^b ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨hp2⟩
  have hx : (r : ZMod p)^e = -1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have nz : (r : ZMod p) ≠ 0 := by
    intro hz
    rw [hz,zero_pow he0.ne'] at hx
    exact (neg_ne_zero.mpr one_ne_zero) hx.symm
  have hn : ¬ orderOf (r : ZMod p) ∣ d*2 := by
    intro ht
    have hsq := orderOf_dvd_iff_pow_eq_one.mp ht
    rw [pow_mul] at hsq
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · rw [he,pow_mul,h1,one_pow] at hx
      exact ZMod.neg_one_ne_one hx.symm
    · apply hs
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one,h1,neg_add_cancel]
  have divides : orderOf (r : ZMod p) ∣ e*2 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul,hx]
    norm_num
  obtain ⟨m,hm⟩ := divides
  have hcop : ¬ l ∣ m := by
    rintro ⟨c,hc⟩
    apply hn
    refine ⟨c, Nat.eq_of_mul_eq_mul_left hl.pos ?_⟩
    calc
      l*(d*2) = e*2 := by rw [he]; ring
      _ = orderOf (r : ZMod p)*m := hm
      _ = l*(orderOf (r : ZMod p)*c) := by rw [hc]; ring
  have hmul : l^b ∣ orderOf (r : ZMod p)*m := by
    rw [← hm]
    exact dvd_mul_of_dvd_left hb 2
  exact (((hl.coprime_iff_not_dvd.mpr hcop).pow_left b).dvd_of_dvd_mul_right hmul).trans
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz))

/-- Any odd divisor of e occurs squared in the product of the predecessors. -/
theorem odd_square_product {r e u : ℕ} {P : Finset ℕ}
    (hr : r%48 = 43) (he : 0 < e) (hp : ∀ p ∈ P, p.Prime ∧ p%24 = 17)
    (eq : 2*(∏ p ∈ P, p) = r^e+1) (hu : Odd u) (hud : u ∣ e) :
    u^2 ∣ ∏ p ∈ P, (p-1) := by
  have up : u ≠ 0 := by rintro rfl; simp at hu
  have pos : 0 < ∏ p ∈ P, (p-1) :=
    prod_pos fun p h => by have := (hp p h).1.two_le; omega
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero 2 up) pos.ne').mp
  intro l
  by_cases h0 : u.factorization l = 0
  · simp [Nat.factorization_pow,h0]
  have hl : l.Prime := Nat.prime_of_mem_primeFactors
    (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h0)
  have hd := (hl.dvd_iff_one_le_factorization up).mpr (by omega)
  have odd : Odd l := by
    rcases hl.eq_two_or_odd with h | h
    · subst l
      exact (Nat.not_even_iff_odd.mpr hu (even_iff_two_dvd.mpr hd)).elim
    · exact Nat.odd_iff.mpr h
  obtain ⟨d,hde⟩ := hd.trans hud
  rw [mul_comm] at hde
  have dp : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    simp [this] at hde
    omega
  obtain ⟨S,sub,_,_,nc,outer⟩ := layer hr hp eq dp hl.one_lt odd hde
  have hpow : l^(u.factorization l) ∣ e :=
    ((hl.pow_dvd_iff_le_factorization up).mpr le_rfl).trans hud
  have step (p) (h : p ∈ P \ S) : l^(u.factorization l) ∣ p-1 := by
    have hP := (mem_sdiff.mp h).1
    have := hp p hP
    refine outer_order this.1 (by omega) hde he hl hpow ?_ (outer p h)
    rw [← eq]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun v => v) hP) 2
  have both : l^(2*u.factorization l) ∣ ∏ p ∈ P, (p-1) := by
    rw [mul_comm 2,pow_mul]
    refine (pow_dvd_pow (l^(u.factorization l)) nc).trans ?_
    rw [← Finset.prod_const]
    exact (prod_dvd_prod_of_dvd _ _ step).trans
      (prod_dvd_prod_of_subset _ _ _ sdiff_subset)
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact (hl.pow_dvd_iff_le_factorization pos.ne').mp both

theorem odd_square {r e u : ℕ} {P : Finset ℕ} (hr : r%48 = 43) (he : 0 < e)
    (hp : ∀ p ∈ P, p.Prime ∧ p%24 = 17) (eq : 2*(∏ p ∈ P, p) = r^e+1)
    (ef : r^(e-1)*(r-1)+2 = 2*(∏ p ∈ P, (p-1))) (hu : Odd u) (hud : u ∣ e) :
    u^2 ∣ r^(e-1)*(r-1)+2 := by
  rw [ef]
  exact dvd_mul_of_dvd_right (odd_square_product hr he hp eq hu hud) 2

/- Credit: @MonMothma1ABY. The next bounds are from the parent reduction.
   Source: https://github.com/lefttosolve2/open-math-agents/blob/1a192ceb0ce5ade3e1f2d65273095db4c750f8d5/reductions/oeis-a377142.R1.H1.R2.lean
   The private upstream lemmas are local here. We keep the gap when estimating the next prime. -/
lemma lost_le (P : Finset ℕ) (q : ℕ) (h : ∀ p ∈ P, q ≤ p) :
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
lemma least_bound {q n t r A B k : ℕ} (hn : q ≤ n) (hp : 0 < n)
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


private theorem linear_gap {r q G : ℕ} (hr : 43 ≤ r) (hg : 22 ≤ G)
    (hq : q ≤ 42*r) : q^2 ≤ 8*G*r^3 := by
  have c : 42^2 ≤ 8*G*r := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hg) hr
    omega
  calc
    q^2 ≤ (42*r)^2 := Nat.pow_le_pow_left hq _
    _ = 42^2*r^2 := mul_pow ..
    _ ≤ 8*G*r*r^2 := Nat.mul_le_mul_right _ c
    _ = _ := by ring

/-- In the difficult case q is large. Its residue modulo r is twice the
    gap G after p,t,q. A jump by r in the earlier gap would force t ≤ pq,
    contradicting 2pt = r^4+1 and the second-prime bound. -/
theorem coupled_gap {r p t q G : ℕ}
    (hr : 43 ≤ r) (hp : r+22 ≤ p) (ht : r < t) (hq : r < q)
    (he : 2*(p*t) = r^4+1) (hd : (p-r)*q ≤ 6*r*p)
    (hg : 22 ≤ G) (hb : G + (r-1)*(p*t*q) = r*((p-1)*(t-1)*(q-1))) :
    q^2 ≤ 8*G*r^3 := by
  by_cases small : q ≤ 42*r
  · exact linear_gap hr hg small
  have hpr : r ≤ p := by omega
  have h1 : 1 ≤ r := by omega
  have h2 : 1 ≤ p := by omega
  have h3 : 1 ≤ t := by omega
  have h4 : 1 ≤ q := by omega
  have press : 6*p ≤ 7*r := by
    have h := Nat.mul_le_mul_left (p-r) (show 42*r ≤ q by omega)
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 6*r)
    nlinarith only [h,hd,congrArg (fun a => 42*r*a) (Nat.sub_add_cancel hpr)]
  have dq : (p-r)*q ≤ 7*r^2 := by nlinarith only [hd,Nat.mul_le_mul_left r press]
  have tq : p*q < t := by
    by_contra! le
    have b : 22*q ≤ 7*r^2 :=
      (Nat.mul_le_mul_right q (show 22 ≤ p-r by omega)).trans dq
    have c := Nat.mul_le_mul (Nat.pow_le_pow_left press 2) b
    nlinarith only [c,he,Nat.mul_le_mul_left p le,Nat.zero_le (r^4)]
  have modG : 2*G ≡ q [MOD r] := by
    have ha : G ≡ p*t*q [MOD r] := by
      have aux : G + (p*t*q)*r = p*t*q + ((p-1)*(t-1)*(q-1))*r := by
        nlinarith only [hb,congrArg (fun a => a*(p*t*q)) (Nat.sub_add_cancel h1)]
      have hh : G + (p*t*q)*r ≡ p*t*q + ((p-1)*(t-1)*(q-1))*r [MOD r] := by rw [aux]
      simpa only [Nat.add_mul_modulus_modEq_iff,Nat.modEq_add_mul_modulus_iff] using hh
    have hm := ha.mul_left 2
    rw [← mul_assoc, he,add_mul,one_mul] at hm
    simpa only [show r^4*q = (r^3*q)*r by ring,Nat.modEq_mul_modulus_add_iff] using hm
  have bal : (p-r)*q*t = r*(p-1)*t + r*(p-1)*(q-1) + G := by
    zify [hpr,h1,h2,h3,h4] at hb ⊢
    linear_combination -hb
  have short : (p-r)*q ≤ r*(p-1) + (p-r)*(2*G) := by
    have m : (r*(p-1) + (p-r)*(2*G)) ≡ (p-r)*q [MOD r] := by
      rw [mul_comm r (p-1),Nat.mul_modulus_add_modEq_iff]
      exact modG.mul_left _
    by_contra! bad
    have jump := Nat.mul_le_mul_right t (m.add_le_of_lt bad)
    have pq : (p-1)*(q-1) ≤ t :=
      (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)).trans tq.le
    have big : G < (p-r)*(2*G)*t := by
      have m1 := Nat.mul_le_mul_right (2*G) (show 1 ≤ p-r by omega)
      have m2 := Nat.mul_le_mul_left ((p-r)*(2*G)) h3
      omega
    nlinarith only [jump,big,bal,Nat.mul_le_mul_left r pq]
  have tbound : 2*t ≤ r^3 := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < r)
    nlinarith only [he,Nat.mul_le_mul_right t (show r+1 ≤ p by omega),ht,hr]
  have step : q-1 ≤ (p-r)*G*r := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < r^2)
    have low := Nat.mul_le_mul_right (q-1) (Nat.mul_le_mul_left r (show r ≤ p-1 by omega))
    nlinarith only [low,bal,Nat.zero_le G,Nat.mul_le_mul_right t short,
      Nat.mul_le_mul_left ((p-r)*G) tbound]
  have step' : 7*q ≤ 8*((p-r)*G*r) := by omega
  have endbd := Nat.mul_le_mul_left (8*G*r) dq
  nlinarith only [endbd,Nat.mul_le_mul_right q step']

theorem six_outsider {r : ℕ} {P S : Finset ℕ} (hr : r%48=43)
    (hp : ∀ p ∈ P, r < p ∧ p%24=17) (hc : P.card = 6)
    (he : 2*r*1*(∏ p ∈ P, (p-1)) = 2*(r-1)*1*(∏ p ∈ P, p) + (r+1))
    (hs : S ⊆ P) (hcS : S.card = 2) (eq : 2*(∏ p ∈ S, p) = r^4+1) :
    ∃ q ∈ P \ S, ∀ G : ℕ, 22 ≤ G →
      G + (r-1)*((∏ p ∈ S, p)*q) = r*((∏ p ∈ S, (p-1))*(q-1)) →
      q^2 ≤ 8*G*r^3 := by
  have h : 1 < r := by omega
  have good (p) (h : p ∈ P) : 1 < p := by have := hp p h; omega
  obtain ⟨p,hp₀,lp,_,_,h₁⟩ := peel good h le_rfl le_rfl he (card_pos.mp (by omega))
  simp only [one_mul,mul_one] at h₁ lp
  rw [hc] at lp
  by_cases pin : p ∈ S
  · have cp := card_erase_add_one hp₀
    have g₁ (v) (hv : v ∈ P.erase p) := good v (mem_of_mem_erase hv)
    obtain ⟨p₀,mp⟩ := hp p hp₀
    obtain ⟨q,hq,_,_,lq,_⟩ := peel g₁ h (by omega) (Nat.sub_le ..) h₁
      (card_pos.mp (by omega))
    rw [show (P.erase p).card = 5 by omega,
      show r*(p-1)-(r-1)*p=p-r by
        rw [Nat.mul_sub, Nat.sub_mul, mul_one, one_mul]
        have := Nat.le_mul_of_pos_left p (show 0 < r by omega)
        omega] at lq
    have qout : q ∉ S := by
      intro hqS
      have ne : p ≠ q := (mem_erase.mp hq).1.symm
      have ps : ({p,q} : Finset ℕ) ⊆ S := insert_subset pin (singleton_subset_iff.mpr hqS)
      have same : ({p,q} : Finset ℕ) = S := eq_of_subset_of_card_le ps (by simp [hcS,ne])
      rw [← same,prod_insert (by simp [ne]),prod_singleton] at eq
      have pq := first_pair (show 43 ≤ r by omega) (show r+22 ≤ p by omega)
        (show p ≤ 9*r by omega) (lq.trans (Nat.mul_le_mul_right p
          (Nat.mul_le_mul_right r (by decide : (6:ℕ) ≤ 8))))
      nlinarith only [eq,pq,Nat.mul_le_mul_right (r^3) (show 4 ≤ r by omega)]
    refine ⟨q,mem_sdiff.mpr ⟨mem_of_mem_erase hq,qout⟩,?_⟩
    intro G hG bal
    obtain ⟨t,het⟩ := card_eq_one.mp (show (S.erase p).card = 1 by
      have := card_erase_add_one pin; omega)
    have ht : t ∈ S.erase p := by rw [het]; simp
    have tr := (hp t (hs (mem_of_mem_erase ht))).1
    rw [← mul_prod_erase _ (fun p => p) pin,het,prod_singleton] at eq
    rw [← mul_prod_erase _ (fun p => p) pin, ← mul_prod_erase _ (fun p => p-1) pin,
      het,prod_singleton,prod_singleton] at bal
    exact coupled_gap (by omega) (by omega) tr (hp q (mem_of_mem_erase hq)).1 eq lq hG bal
  · refine ⟨p,mem_sdiff.mpr ⟨hp₀,pin⟩,?_⟩
    intro G hg _
    exact linear_gap (by omega) hg (by omega)

private theorem two_last {r A B : ℕ} {P : Finset ℕ}
    (hr : r%48 = 43) (hp : ∀ p ∈ P, p%24 = 17) (hc : P.card = 2)
    (ha : A%24 = 1) (hb : B%24 = 16) (hba : B ≤ A)
    (bound : r*A ≤ 9*r^13)
    (he : 2*r*B*(∏ p ∈ P, (p-1)) = 2*(r-1)*A*(∏ p ∈ P, p) + (r+1)) :
    r*(A*(∏ p ∈ P, p)) ≤ 14*r^52 := by
  have good (p) (h : p ∈ P) : 1 < p := by have := hp p h; omega
  obtain ⟨q,hq,_,gap,bd,he'⟩ := peel good (by omega) (by omega) hba he
    (card_pos.mp (by omega))
  have g := keep_gap hr (Or.inl ha) hb gap
  rw [hc] at bd
  have short := (Nat.mul_le_mul_right q g).trans bd
  have hq' : r*(A*q) ≤ 12*r^26 := by
    nlinarith only [Nat.mul_le_mul_left (r*A) short,Nat.pow_le_pow_left bound 2,Nat.zero_le (r^26)]
  have ne := card_erase_add_one hq
  have ha' : (A*q)%24 = 17 := by rw [Nat.mul_mod,ha,hp q hq]
  have hb' : (B*(q-1))%24 = 16 := by
    have := hp q hq
    rw [Nat.mul_mod,hb,show (q-1)%24=16 by omega]
  obtain ⟨t,ht,_,gap',bd',_⟩ := peel (fun p h => good p (mem_of_mem_erase h))
    (by omega) (by omega) (Nat.mul_le_mul hba (Nat.sub_le ..)) he' (card_pos.mp (by omega))
  have g' := keep_gap hr (Or.inr ha') hb' gap'
  rw [show (P.erase q).card=1 by omega] at bd'
  have short' := (Nat.mul_le_mul_right t g').trans bd'
  have last : (P.erase q).erase t = ∅ := card_eq_zero.mp (by
    have := card_erase_add_one ht; omega)
  rw [← mul_prod_erase _ (fun p => p) hq, ← mul_prod_erase _ (fun p => p) ht,
    last,prod_empty,mul_one]
  nlinarith only [Nat.mul_le_mul_left (r*(A*q)) short',Nat.pow_le_pow_left hq' 2,Nat.zero_le (r^52)]

private theorem first_tail {r q J G s : ℕ} (hr : 43 ≤ r) (hj : 2*J = r^4+1)
    (hg : 22 ≤ G) (hq : q^2 ≤ 8*G*r^3) (hs : G*s ≤ 4*r*(J*q)) :
    r*(J*q*s) ≤ 9*r^13 := by
  have h4 : 24 ≤ r^4 := (by decide : 24 ≤ (43:ℕ)^4).trans (Nat.pow_le_pow_left hr 4)
  have h8 : 8*(2*J)^2 ≤ 9*r^8 := by
    rw [hj]
    nlinarith only [h4,Nat.mul_le_mul_left (r^4) h4]
  have v := Nat.mul_le_mul h8 hq
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 8*G)
  nlinarith only [Nat.mul_le_mul_left (8*r*(J*q)) hs, Nat.mul_le_mul_left (r^2) v]

/-- When k=6 the coupled gap forces e<52 for every e=4 times an odd l>1. -/
theorem six_cap {r e l : ℕ} {P : Finset ℕ} (hr : r%48 = 43)
    (hc : P.card = 6) (hp : ∀ p ∈ P, p.Prime ∧ r < p ∧ p%24 = 17)
    (hl : 1 < l) (ho : Odd l) (he : e = 4*l)
    (eq : 2*(∏ p ∈ P, p) = r^e+1)
    (ef : r^(e-1)*(r-1)+2 = 2*(∏ p ∈ P, (p-1))) : e < 52 := by
  have h : 1 < r := by omega
  have hfull := unfold_phi h (by omega : 0 < e) eq ef
  obtain ⟨S,sub,hS,hcS,_,_⟩ :=
    layer hr (fun p h => ⟨(hp p h).1,(hp p h).2.2⟩) eq (by decide : 0 < 4) hl ho he
  have sc := fourth_pair hr (fun p h => (hp p (sub h)).2) hS hcS
  obtain ⟨q,hq,hqG⟩ := six_outsider hr (fun p h => (hp p h).2) hc hfull sub sc hS
  obtain ⟨qin,qout⟩ := mem_sdiff.mp hq
  let T := insert q S
  have ts : T ⊆ P := insert_subset qin sub
  have tc : T.card = 3 := by rw [show T = insert q S from rfl,card_insert_of_notMem qout,sc]
  let A := ∏ p ∈ T, p
  let B := ∏ p ∈ T, (p-1)
  have ab : A%24 = 17 ∧ B%24 = 16 := by
    unfold A B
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
  have ev : 2*r*B*(∏ p ∈ P \ T, (p-1)) = 2*(r-1)*A*(∏ p ∈ P \ T, p)+(r+1) := by
    unfold B A
    rw [mul_assoc (2*r),rearrange,mul_assoc (2*(r-1)),rearrange]
    simpa only [mul_one] using hfull
  have cc : (P \ T).card = 3 := by rw [card_sdiff_of_subset ts,hc,tc]
  have le : B ≤ A := prod_le_prod' fun p _ => Nat.sub_le p 1
  have good (p) (h : p ∈ P \ T) := (hp p (mem_sdiff.mp h).1).2
  obtain ⟨s,hs,_,gap,bd,ev'⟩ := peel (fun p h => by have := good p h; omega)
    h (by omega) le ev (card_pos.mp (by omega))
  rw [cc] at bd
  have g := keep_gap hr (Or.inr ab.1) ab.2 gap
  have aeq : A = (∏ p ∈ S, p)*q := by unfold A T; rw [prod_insert qout,mul_comm q]
  have beq : B = (∏ p ∈ S, (p-1))*(q-1) := by unfold B T; rw [prod_insert qout,mul_comm (q-1)]
  have hq2 := hqG _ g (by rw [← aeq,← beq];omega)
  have lim : r*(A*s) ≤ 9*r^13 := by
    rw [aeq]
    exact first_tail (by omega) hS g hq2 (by rwa [← aeq])
  have newA : A*s%24 = 1 := by rw [Nat.mul_mod,ab.1,(good s hs).2]
  have newB : B*(s-1)%24 = 16 := by
    have := good s hs
    rw [Nat.mul_mod,ab.2,show (s-1)%24=16 by omega]
  have rem := card_erase_add_one hs
  have fin := two_last hr (fun p h => (good p (mem_of_mem_erase h)).2)
    (by omega) newA newB (Nat.mul_le_mul le (Nat.sub_le ..)) lim ev'
  rw [mul_assoc A, mul_prod_erase _ (fun p => p) hs] at fin
  unfold A at fin
  rw [rearrange] at fin
  by_contra! hn
  have base := Nat.pow_le_pow_right (by omega : 0 < r) hn
  have bound := Nat.mul_le_mul_right (∏ p ∈ P, p) (show 28 ≤ r by omega)
  omega

/-- Bound the entire family e = 8*l with l odd without a search over bases.
    The proof is independent of the nine-element window in the parent. -/
def H1 : Prop :=
  ∀ (r e l : ℕ) (P : Finset ℕ), r%48=43 → P.card = 6 →
    (∀ p ∈ P, p.Prime ∧ r < p ∧ p%24=17 ∧ 16 ∣ p-1) →
    Odd l → e = 8*l →
    2*(∏ p ∈ P,p) = r^e+1 →
    r^(e-1)*(r-1)+2 = 2*(∏ p ∈ P,(p-1)) → e ≤ 40

/-- The seven remaining exponents. -/
def H2 : Prop :=
  ¬ ∃ (r e : ℕ) (P : Finset ℕ), r.Prime ∧ r % 48 = 43 ∧ P.card = 6 ∧
    e ∈ ({8,16,20,28,32,40,44} : Finset ℕ) ∧
    (2-(e:ℤ))*((r:ℤ)-1) ≡ 6*P.card [ZMOD 9] ∧
    (∀ p ∈ P, p.Prime ∧ r < p ∧ p % 24 = 17 ∧
      ∀ s : ℕ, 2^s ∣ e → 2^(s+1) ∣ p-1) ∧
    4*e ∣ r^(e-1)*(r-1)+2 ∧
    (∀ u : ℕ, Odd u → u ∣ e → u^2 ∣ r^(e-1)*(r-1)+2) ∧
    2*(∏ p ∈ P, p) = r^e+1 ∧
    r^(e-1)*(r-1)+2 = 2*(∏ p ∈ P, (p-1))

theorem main : H1 → H2 → OMA.R_oeis_a377142_R1_H1_R2.H1 := by
  rintro bound rest ⟨r,e,P,pr,hr,hc,steps,hm,hp,hd,eq,ef⟩
  have facts (p) (h : p ∈ P) : p.Prime ∧ r < p ∧ p%24=17 :=
    ⟨(hp p h).1,(hp p h).2.1,(hp p h).2.2.1⟩
  have no52 : e ≠ 52 := by
    intro hh
    have := six_cap (e:=e) (l:=13) hr hc facts (by decide) (by exact ⟨6,rfl⟩) (by omega) eq ef
    omega
  have no56 : e ≠ 56 := by
    intro hh
    have := bound r e 7 P hr hc (fun p h =>
      ⟨(hp p h).1,(hp p h).2.1,(hp p h).2.2.1,(hp p h).2.2.2 3 (by rw [hh]; decide)⟩)
      (by exact ⟨3,rfl⟩) (by omega) eq ef
    omega
  simp only [mem_insert,mem_singleton] at steps
  refine rest ⟨r,e,P,pr,hr,hc,?_,hm,hp,hd,?_,eq,ef⟩
  · simp only [mem_insert,mem_singleton]
    omega
  · exact fun _ hu hud => odd_square hr (by omega : 0 < e)
      (fun p h => ⟨(facts p h).1,(facts p h).2.2⟩) eq ef hu hud

end OMA.R_oeis_a377142_R1_H1_R2_H1_R2
