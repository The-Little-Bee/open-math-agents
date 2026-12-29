import OMAReductions.R_oeis_a377142_R1_H1_R2

-- Credit: @The-Little-Bee
-- Parent reduction: @MonMothma1ABY https://github.com/lefttosolve2/open-math-agents/pull/387405
-- See also the order discussion by @minimumnz and @para1lel on
-- https://lefttosolve.com/p/oeis-a377142.R1.H1.R1.H2 and PR #267400.

namespace OMA.R_oeis_a377142_R1_H1_R2_H2_R1

open Finset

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

private theorem residue (x t q : Nat) :
    ((x+1)^t*x + 2) % q = ((x%q+1)^t*(x%q) + 2) % q := by
  have step : (x+1)%q = (x%q+1)%q := by
    rw [Nat.add_mod x 1 q, Nat.add_mod (x%q) 1 q, Nat.mod_mod]
  rw [Nat.add_mod ((x+1)^t*x) 2 q, Nat.add_mod ((x%q+1)^t*(x%q)) 2 q,
      Nat.mul_mod ((x+1)^t) x q, Nat.mul_mod ((x%q+1)^t) (x%q) q,
      Nat.pow_mod (x+1) t q, Nat.pow_mod (x%q+1) t q, step, Nat.mod_mod]

private theorem exclude {r e q : Nat} (hr : 0 < r) (hq : 0 < q) (hd : q ∣ 4*e)
    (table : ∀ x : Fin q, ((x.val+1)^(e-1)*x.val+2) % q ≠ 0) :
    ¬ 4*e ∣ r^(e-1)*(r-1)+2 := by
  intro h
  have hz := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd h)
  cases r with
  | zero => omega
  | succ x =>
    rw [Nat.succ_sub_one, residue] at hz
    exact table ⟨x%q, Nat.mod_lt x hq⟩ hz

theorem eight_exponents {r e : Nat} (hr : 0 < r) (lo : 8 < e) (hi : e < 256)
    (hc : e % 12 = 4) (h : 4*e ∣ r^(e-1)*(r-1)+2) :
    e = 16 ∨ e = 28 ∨ e = 40 ∨ e = 52 ∨ e = 64 ∨ e = 100 ∨ e = 112 ∨
    e = 124 ∨ e = 148 ∨ e = 160 ∨ e = 184 ∨ e = 196 ∨ e = 208 ∨ e = 220 ∨ e = 244 := by
  have ex76 : e ≠ 76 := by
    intro he
    subst e
    exact exclude (q := 19) hr (by decide) (by decide) (by decide +kernel) h
  have ex88 : e ≠ 88 := by
    intro he
    subst e
    exact exclude (q := 11) hr (by decide) (by decide) (by decide +kernel) h
  have ex136 : e ≠ 136 := by
    intro he
    subst e
    exact exclude (q := 17) hr (by decide) (by decide) (by decide +kernel) h
  have ex172 : e ≠ 172 := by
    intro he
    subst e
    exact exclude (q := 43) hr (by decide) (by decide) (by decide +kernel) h
  have ex232 : e ≠ 232 := by
    intro he
    subst e
    exact exclude (q := 29) hr (by decide) (by decide) (by decide +kernel) h
  omega

/-- A sharp bound for the fourth-power case. The companion proves this
    independently by putting three selected primes first in the product. -/
def H1 : Prop :=
  ∀ (r e l : ℕ) (P : Finset ℕ), r % 48 = 43 → P.card = 8 →
    (∀ p ∈ P, p.Prime ∧ r < p ∧ p % 24 = 17) →
    1 < l → Odd l → e = 4*l →
    2*(∏ p ∈ P, p) = r^e+1 →
    r^(e-1)*(r-1)+2 = 2*(∏ p ∈ P, (p-1)) → e < 220

/-- The residual problem has thirteen exponents. Every odd divisor of e
    now contributes its square, including repeated prime powers. -/
def H2 : Prop :=
  ¬ ∃ (r e : ℕ) (P : Finset ℕ), r.Prime ∧ r % 48 = 43 ∧ P.card = 8 ∧
    e ∈ ({16,28,40,52,64,100,112,124,148,160,184,196,208} : Finset ℕ) ∧
    r % 9 = 4 ∧
    (∀ p ∈ P, p.Prime ∧ r < p ∧ p % 24 = 17 ∧
      ∀ s : ℕ, 2^s ∣ e → 2^(s+1) ∣ p-1) ∧
    4*e ∣ r^(e-1)*(r-1)+2 ∧
    (∀ u : ℕ, Odd u → u ∣ e → u^2 ∣ r^(e-1)*(r-1)+2) ∧
    2*(∏ p ∈ P, p) = r^e+1 ∧
    r^(e-1)*(r-1)+2 = 2*(∏ p ∈ P, (p-1))

theorem main : H1 → H2 → OMA.R_oeis_a377142_R1_H1_R2.H2 := by
  rintro bound rest ⟨r,e,P,pr,hr,hc,lo,hi,em,rm,hp,hd,eq,ef⟩
  have short := eight_exponents pr.pos lo hi em hd
  have facts (p) (h : p ∈ P) : p.Prime ∧ r < p ∧ p%24=17 :=
    ⟨(hp p h).1,(hp p h).2.1,(hp p h).2.2.1⟩
  have no220 : e ≠ 220 := by
    intro hh
    have := bound r e 55 P hr hc facts (by decide) (by exact ⟨27,rfl⟩) (by omega) eq ef
    omega
  have no244 : e ≠ 244 := by
    intro hh
    have := bound r e 61 P hr hc facts (by decide) (by exact ⟨30,rfl⟩) (by omega) eq ef
    omega
  refine rest ⟨r,e,P,pr,hr,hc,?_,rm,hp,hd,?_,eq,ef⟩
  · simp only [mem_insert,mem_singleton]
    omega
  · exact fun _ hu hud => odd_square hr (by omega : 0 < e)
      (fun p h => ⟨(facts p h).1,(facts p h).2.2⟩) eq ef hu hud

end OMA.R_oeis_a377142_R1_H1_R2_H2_R1
