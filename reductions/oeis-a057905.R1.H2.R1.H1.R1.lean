import OMAReductions.R_oeis_a057905_R1_H2_R1
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Tactic.LinearCombination

/-!
# Cube-free cores of the four-cube exceptions

Credit: @The-Little-Bee with Codex. This continues @John-A-McMahon's
scaling reduction (#150603) of @Ciphore's upper-bound step for the
positive-cube conjecture in OEIS A057905.

Write N = 7373170279850. Call n critical if removing any prime cube
leaves an exception at most N. The first counterexample away from
multiples of eight must be critical. Above N² a critical n with a prime
cube divisor has a unique form m*p³, with m a cube-free exception at
most N. Thus the only unbounded problems are the cube-free tail itself
and prime denominators for a fixed finite set of cores.
-/

namespace OMA.R_oeis_a057905_R1_H2_R1_H1_R1

open OMA.S_oeis_a057905

/-- The cube-free tail. -/
def H1 : Prop :=
  ∀ n : ℕ, 7373170279850 < n → (∀ p : ℕ, p.Prime → ¬ p^3 ∣ n) → n ∉ S

/-- For each cube-free exception m up to N, represent m by four positive
rational cubes with common denominator p whenever m*p³ crosses N.
The final condition makes p the least common denominator. -/
def H2 : Prop :=
  ∀ m p : ℕ, m ∈ S → m ≤ 7373170279850 → (∀ q : ℕ, q.Prime → ¬ q^3 ∣ m) →
    p.Prime → p ≠ 2 → 7373170279850 < m*p^3 →
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a^3 + b^3 + c^3 + d^3 = m*p^3 ∧ ¬ (p ∣ a ∧ p ∣ b ∧ p ∣ c ∧ p ∣ d)

/-- A finite band. Only check critical products with two prime cube
factors, allowing the same prime twice. -/
def H3 : Prop :=
  ∀ n : ℕ, 7373170279850 < n → n ≤ 7373170279850^2 → ¬ 8 ∣ n →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p^3*q^3 ∣ n) →
    (∀ r m : ℕ, r.Prime → n = m*r^3 → m ∈ S ∧ m ≤ 7373170279850) → n ∉ S

/-- Every representation of a critical number is primitive. In fact,
one only needs to test the quotient by a putative common prime. -/
theorem primitive_representation {a b c d p m : ℕ} (hp : p.Prime) (hm : m ∈ S)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a^3 + b^3 + c^3 + d^3 = m*p^3) :
    ¬ (p ∣ a ∧ p ∣ b ∧ p ∣ c ∧ p ∣ d) := by
  rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩, ⟨w, rfl⟩⟩
  refine hm.2 ⟨x, y, z, w, Nat.pos_of_mul_pos_left ha, Nat.pos_of_mul_pos_left hb,
    Nat.pos_of_mul_pos_left hc, Nat.pos_of_mul_pos_left hd, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 3)
  rw [← he]
  ring

private theorem below_exception {m p : ℕ} (hp : p.Prime) (hn : m*p^3 ∈ S) : m ∈ S := by
  refine ⟨Nat.pos_of_mul_pos_right hn.1, ?_⟩
  rintro ⟨a, b, c, d, ha, hb, hc, hd, he⟩
  refine hn.2 ⟨a*p, b*p, c*p, d*p, Nat.mul_pos ha hp.pos, Nat.mul_pos hb hp.pos,
    Nat.mul_pos hc hp.pos, Nat.mul_pos hd hp.pos, ?_⟩
  rw [← he]
  ring

private theorem only_prime {m p q : ℕ} (cf : ∀ r : ℕ, r.Prime → ¬ r^3 ∣ m)
    (hp : p.Prime) (hq : q.Prime) (h : q^3 ∣ m*p^3) : q = p := by
  by_contra ne
  have co := ((Nat.coprime_primes hq hp).mpr ne).pow 3 3
  exact cf q hq (co.dvd_of_dvd_mul_right h)

/-- If a second cube remains in m, removing either prime cube gives
a quotient at most N. The argument works also when p = q. -/
private theorem band_bound {n m p q : ℕ}
    (crit : ∀ r t : ℕ, r.Prime → n = t*r^3 → t ∈ S ∧ t ≤ 7373170279850)
    (hp : p.Prime) (he : n = m*p^3) (hq : q.Prime) (hd : q^3 ∣ m) :
    n ≤ 7373170279850^2 := by
  have hm := (crit p m hp he).2
  obtain ⟨v, hv⟩ := hd
  have hvpos : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ (crit p m hp he).1.1)
  have hq' := (crit q (v*p^3) hq (by rw [he, hv]; ring)).2
  have hp' := (Nat.le_mul_of_pos_left (p^3) hvpos).trans hq'
  rw [he, pow_two]
  exact Nat.mul_le_mul hm hp'

/-- Exact classification above the finite band. No global conjecture
about sums of cubes enters either implication. -/
theorem tail_classification {n : ℕ} (hn : 7373170279850^2 < n) :
    ((∃ p : ℕ, p.Prime ∧ p^3 ∣ n) ∧
      (∀ p m : ℕ, p.Prime → n = m*p^3 → m ∈ S ∧ m ≤ 7373170279850)) ↔
    ∃! t : ℕ × ℕ, t.1 ∈ S ∧ t.1 ≤ 7373170279850 ∧
      (∀ q : ℕ, q.Prime → ¬ q^3 ∣ t.1) ∧ t.2.Prime ∧ n = t.1*t.2^3 := by
  constructor
  · rintro ⟨⟨p, hp, m, em⟩, crit⟩
    have he : n = m*p^3 := em.trans (mul_comm _ _)
    obtain ⟨hm, hmle⟩ := crit p m hp he
    have cf : ∀ q : ℕ, q.Prime → ¬ q^3 ∣ m :=
      fun q hq hdiv => hn.not_ge (band_bound crit hp he hq hdiv)
    refine ⟨(m,p), ⟨hm, hmle, cf, hp, he⟩, ?_⟩
    rintro ⟨v,q⟩ ⟨_, _, _, hq, hv⟩
    change n = v*q^3 at hv
    have eq : q = p := only_prime cf hp hq (by rw [← he, hv]; exact dvd_mul_left _ _)
    subst q
    have : v = m := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 3) (hv.symm.trans he)
    exact Prod.ext this rfl
  · rintro ⟨⟨m,p⟩, ⟨hm, hmle, cf, hp, he⟩, _⟩
    change n = m*p^3 at he
    refine ⟨⟨p, hp, by rw [he]; exact dvd_mul_left _ _⟩, ?_⟩
    intro q v hq hv
    have eq : q = p := only_prime (m := m) (p := p) cf hp hq
      (by rw [← he, hv]; exact dvd_mul_left _ _)
    subst q
    have : v = m := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 3) (hv.symm.trans he)
    exact this.symm ▸ And.intro hm hmle

private theorem count_pairs {N : ℕ} {A P : Finset ℕ}
    (ha : ∀ n ∈ A, ∃ m p : ℕ, 0 < m ∧ m ≤ N ∧ p ∈ P ∧ n = m*p^3) :
    A.card ≤ N * P.card := by
  let pairs := Finset.range N ×ˢ P
  have sub : A ⊆ pairs.image (fun t => (t.1+1)*t.2^3) := by
    intro n hn
    obtain ⟨m,p,pos,hm,hp,he⟩ := ha n hn
    refine Finset.mem_image.mpr ⟨(m-1,p), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by change m-1 < N; omega), hp⟩, ?_⟩
    change (m-1+1)*p^3 = n
    rw [Nat.sub_add_cancel pos, ← he]
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp [pairs]))

/-- Up to T³ (exclusive), the non-cube-free critical tail has at most
N times the number of primes below T candidates. -/
theorem tail_count (T : ℕ) (A : Finset ℕ)
    (ha : ∀ n ∈ A, 7373170279850^2 < n ∧ n < T^3 ∧
      (∃ p : ℕ, p.Prime ∧ p^3 ∣ n) ∧
      (∀ p m : ℕ, p.Prime → n = m*p^3 → m ∈ S ∧ m ≤ 7373170279850)) :
    A.card ≤ 7373170279850 * ((Finset.range T).filter Nat.Prime).card := by
  apply count_pairs
  intro n hn
  obtain ⟨large, small, rest⟩ := ha n hn
  obtain ⟨⟨m,p⟩, ⟨hm, hmle, _, hp, he⟩, _⟩ := (tail_classification large).mp rest
  change n = m*p^3 at he
  have pos : 0 < m := hm.1
  have lt : p < T := by
    by_contra! h
    exact small.not_ge (he.symm ▸ (Nat.pow_le_pow_left h 3).trans
      (Nat.le_mul_of_pos_left (p^3) pos))
  exact ⟨m,p,pos,hmle,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,hp⟩,he⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a057905_R1_H2_R1.H1 := by
  intro h1 h2 h3 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro large odd8
    by_contra bad
    have exc : n ∈ S := ⟨by omega, bad⟩
    have crit : ∀ p m : ℕ, p.Prime → n = m*p^3 → m ∈ S ∧ m ≤ 7373170279850 := by
      intro p m hp he
      have hm := below_exception hp (he ▸ exc : m*p^3 ∈ S)
      refine ⟨hm, le_of_not_gt (fun big => hm.2 (ih m ?_ big ?_))⟩
      · rw [he]
        exact lt_mul_of_one_lt_right hm.1 (one_lt_pow₀ hp.one_lt (by decide))
      · exact fun hd => odd8 (he.symm ▸ dvd_mul_of_dvd_left hd (p^3))
    by_cases cf : ∀ p : ℕ, p.Prime → ¬ p^3 ∣ n
    · exact h1 n large cf exc
    push Not at cf
    obtain ⟨p, hp, m, em⟩ := cf
    have he : n = m*p^3 := em.trans (mul_comm _ _)
    obtain ⟨hm, hmle⟩ := crit p m hp he
    by_cases core : ∀ q : ℕ, q.Prime → ¬ q^3 ∣ m
    · have ne : p ≠ 2 := by
        rintro rfl
        exact odd8 (he.symm ▸ (dvd_mul_left (2^3) m))
      obtain ⟨a,b,c,d,ha,hb,hc,hd,eq,_⟩ := h2 m p hm hmle core hp ne (he ▸ large)
      exact bad ⟨a,b,c,d,ha,hb,hc,hd,eq.trans he.symm⟩
    push Not at core
    obtain ⟨q, hq, v, hv⟩ := core
    have bound := band_bound crit hp he hq ⟨v,hv⟩
    exact h3 n large bound odd8 ⟨p,q,hp,hq,v,by rw [he,hv]; ring⟩ crit exc

/-- Each obligation follows from the original nonmultiple-of-eight step. -/
theorem exact_reduction : OMA.R_oeis_a057905_R1_H2_R1.H1 ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨?_, fun h => main h.1 h.2.1 h.2.2⟩
  intro ht
  refine ⟨?_, ?_, ?_⟩
  · intro n large cf hn
    exact hn.2 (ht n large (cf 2 Nat.prime_two))
  · intro m p hm _ cf hp ne large
    have h8 : ¬ 8 ∣ m*p^3 := fun hd => ne (only_prime cf hp Nat.prime_two hd).symm
    obtain ⟨a,b,c,d,ha,hb,hc,hd,he⟩ := ht _ large h8
    exact ⟨a,b,c,d,ha,hb,hc,hd,he,primitive_representation hp hm ha hb hc hd he⟩
  · intro n large _ h8 _ _ hn
    exact hn.2 (ht n large h8)

/-!
# A quantitative family in the cube-free tail of A057905

For every prime p with 7373170279850 < 4p³, more than three quarters of the
p potential parameters 0 ≤ x < p give distinct cube-free integers in (4p³, 10p³)
represented by four positive cubes. We use a union bound over prime
cubes dividing 2p² + 3x² and elementary spacing of the two roots.
This leaves the rest of the cube-free tail open.
-/

open Finset

private theorem four_cubes {p x : ℕ} (hx : x < p) :
    2*p*(2*p^2 + 3*x^2) ∉ S := by
  intro h
  have hp : 0 < p := by omega
  refine h.2 ⟨p+x, p-x, p, p, by omega, by omega, hp, hp, ?_⟩
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hx.le
  rw [hy, Nat.add_sub_cancel_left]
  ring

private theorem interval {p x : ℕ} (hx : 0 < x) (hl : x < p) :
    4*p^3 < 2*p*(2*p^2 + 3*x^2) ∧ 2*p*(2*p^2 + 3*x^2) < 10*p^3 := by
  have hp : 0 < p := by omega
  constructor
  · nlinarith [Nat.mul_pos hp (pow_pos hx 2)]
  · nlinarith [Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0)) hp]

private theorem injective_target {p : ℕ} (hp : 0 < p) :
    Function.Injective (fun x : ℕ => 2*p*(2*p^2 + 3*x^2)) := by
  apply StrictMono.injective
  intro x y hxy
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left hxy (by decide : 2 ≠ 0)) (by decide : 0 < 3)) _) (by omega)

-- Here 10985 = 5 * 13^3. A prime with q^3 ≤ 5p^2 must satisfy 13q ≤ p.
private theorem sieve_small {p x : ℕ} (hp : p.Prime) (hp' : 10985 < p) :
    ¬ 2^3 ∣ 2*p*(2*p^2 + 3*x^2) := by
  intro h
  rw [Nat.mul_assoc] at h
  have h4 : 4 ∣ p*(2*p^2 + 3*x^2) :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
  have hco := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h4' : 4 ∣ 2*p^2 + 3*x^2 := (hco.pow_left 2).dvd_of_dvd_mul_left h4
  have h2 : ¬2 ∣ p^2 := fun e =>
    Nat.prime_two.coprime_iff_not_dvd.mp hco (Nat.prime_two.dvd_of_dvd_pow e)
  have hx : 2 ∣ x := by
    have h' : 2 ∣ 2*p^2 + 3*x^2 := dvd_trans (by decide : 2 ∣ 4) h4'
    exact Nat.prime_two.dvd_of_dvd_pow
      ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide) |>.dvd_of_dvd_mul_left
        ((Nat.dvd_add_iff_right (dvd_mul_right 2 (p^2))).mpr h'))
  have hxx : 4 ∣ 3*x^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hx 2) _
  exact h2 (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    ((Nat.dvd_add_iff_left hxx).mpr h4'))

private theorem sieve_support {p x q : ℕ} (hp : p.Prime) (hp' : 10985 < p)
    (hx : 0 < x) (hl : x < p) (hq : q.Prime) (hd : q^3 ∣ 2*p*(2*p^2 + 3*x^2)) :
    5 ≤ q ∧ q ≤ p/13 ∧ q^3 ∣ 2*p^2 + 3*x^2 ∧ ¬ q ∣ x := by
  have h2 : q ≠ 2 := by
    rintro rfl
    exact sieve_small hp hp' hd
  have hco := (Nat.coprime_primes hq Nat.prime_two).mpr h2
  have hqp : q ≠ p := by
    rintro rfl
    have h' : q^3 ∣ q*(2*q^2 + 3*x^2) := by
      rw [Nat.mul_assoc] at hd
      exact (hco.pow_left 3).dvd_of_dvd_mul_left hd
    have h'' : q ∣ 2*q^2 + 3*x^2 := by
      apply Nat.dvd_of_mul_dvd_mul_left hq.pos
      exact dvd_trans (by rw [← pow_two]; exact Nat.pow_dvd_pow _ (by decide : 2 ≤ 3)) h'
    have hx' : q ∣ 3*x^2 := (Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) 2)).mpr h''
    have co3 := (Nat.coprime_primes hq Nat.prime_three).mpr (by omega)
    exact (Nat.not_le.mpr hl) (Nat.le_of_dvd hx
      (hq.dvd_of_dvd_pow (co3.dvd_of_dvd_mul_left hx')))
  have cop := (Nat.coprime_primes hq hp).mpr hqp
  have hg := ((hco.mul_right cop).pow_left 3).dvd_of_dvd_mul_left hd
  have hnd : ¬ q ∣ 3*x^2 := by
    intro e
    have hj : q ∣ 2*p^2 := (Nat.dvd_add_iff_left e).mpr
      (dvd_trans (dvd_pow_self _ (by decide : 3 ≠ 0)) hg)
    exact hq.coprime_iff_not_dvd.mp cop (hq.dvd_of_dvd_pow (hco.dvd_of_dvd_mul_left hj))
  have h3 : q ≠ 3 := by
    rintro rfl
    exact hnd (dvd_mul_right _ _)
  have h4 : q ≠ 4 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 4) hq
  have h5 : 5 ≤ q := by have := hq.two_le; omega
  refine ⟨h5, ?_, hg, fun e => hnd (dvd_mul_of_dvd_right
    (dvd_pow e (by decide : 2 ≠ 0)) _)⟩
  have hp0 : 0 < p := hp.pos
  have hb : q^3 ≤ 5*p^2 := by
    have hs := Nat.le_of_dvd (by nlinarith [pow_pos hp0 2] : 0 < 2*p^2 + 3*x^2) hg
    nlinarith [Nat.pow_le_pow_left hl.le 2]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 13)).mpr
  by_contra! hlarge
  have ho := Nat.pow_lt_pow_left hlarge (by decide : 3 ≠ 0)
  nlinarith [Nat.mul_lt_mul_of_pos_right hp' (pow_pos hp0 2)]

/-- Two unit roots of the same quadratic are equal up to sign modulo q³. -/
private theorem sieve_roots_le {p q x y : ℕ} (h : x ≤ y)
    (hq : q.Prime) (h5 : 5 ≤ q) (hx : q^3 ∣ 2*p^2 + 3*x^2)
    (hy : q^3 ∣ 2*p^2 + 3*y^2) (hqx : ¬ q ∣ x) :
    x ≡ y [MOD q^3] ∨ q^3 ∣ x+y := by
  have hs : q^3 ∣ 3*((y-x)*(x+y)) := by
    have he : 3*((y-x)*(x+y)) + (2*p^2 + 3*x^2) = 2*p^2 + 3*y^2 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      rw [hk, Nat.add_sub_cancel_left]
      ring
    apply (Nat.dvd_add_iff_left hx).mpr
    rw [he]
    exact hy
  have h3 := (Nat.coprime_primes hq Nat.prime_three).mpr (by omega)
  have he := (h3.pow_left 3).dvd_of_dvd_mul_left hs
  by_cases hd : q ∣ x+y
  · have hn : ¬ q ∣ y-x := by
      intro d
      have H : q ∣ 2*x := by
        rw [show 2*x = (x+y)-(y-x) by omega]
        exact Nat.dvd_sub hd d
      exact hqx (((Nat.coprime_primes hq Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left H)
    exact .inr (((hq.coprime_iff_not_dvd.mpr hn).pow_left 3).dvd_of_dvd_mul_left he)
  · exact .inl ((Nat.modEq_iff_dvd' h).mpr
      (((hq.coprime_iff_not_dvd.mpr hd).pow_left 3).dvd_of_dvd_mul_right he))

private theorem sieve_roots {p q x y : ℕ}
    (hq : q.Prime) (h5 : 5 ≤ q) (hx : q^3 ∣ 2*p^2 + 3*x^2)
    (hy : q^3 ∣ 2*p^2 + 3*y^2) (hqx : ¬ q ∣ x) (hqy : ¬ q ∣ y) :
    x ≡ y [MOD q^3] ∨ q^3 ∣ x+y := by
  rcases le_total x y with h|h
  · exact sieve_roots_le h hq h5 hx hy hqx
  · rw [Nat.add_comm]
    exact (sieve_roots_le h hq h5 hy hx hqy).imp_left Nat.ModEq.symm

/-- In each congruence class the quotient gives an injective index. -/
private theorem sieve_class_count {p m : ℕ} {s : Finset ℕ}
    (hs : ∀ x ∈ s, x < p) (h : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [MOD m]) :
    s.card ≤ p / m + 1 := by
  rw [← card_range (p / m + 1)]
  refine card_le_card_of_injOn (fun x => x / m) ?_ ?_
  · intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs x hx).le))
  · intro x hx y hy hxy
    change x / m = y / m at hxy
    have he : x % m = y % m := h x hx y hy
    exact calc
      x = x % m + m * (x / m) := (Nat.mod_add_div _ _).symm
      _ = y % m + m * (y / m) := by rw [hxy, he]
      _ = y := Nat.mod_add_div _ _

private theorem sieve_local {p q : ℕ} {s : Finset ℕ}
    (hs : ∀ x ∈ s, x < p)
    (hr : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [MOD q^3] ∨ q^3 ∣ x+y) :
    s.card ≤ 2 * (p/q^3 + 1) := by
  classical
  by_cases he : s.Nonempty
  · obtain ⟨a, ha⟩ := he
    let u := s.filter (fun x => x ≡ a [MOD q^3])
    let v := s.filter (fun x => q^3 ∣ x+a)
    have hu : u.card ≤ p/q^3 + 1 := by
      apply sieve_class_count (fun x hx => hs x (mem_filter.mp hx).1)
      intro x hx y hy
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hv : v.card ≤ p/q^3 + 1 := by
      apply sieve_class_count (fun x hx => hs x (mem_filter.mp hx).1)
      intro x hx y hy
      have hx' := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hx).2
      have hy' := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hy).2
      exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl a) (hx'.trans hy'.symm)
    have hc : s ⊆ u ∪ v := by
      intro x hx
      unfold u v
      rw [mem_union, mem_filter, mem_filter]
      exact (hr x hx a ha).imp (fun e => ⟨hx, e⟩) (fun e => ⟨hx, e⟩)
    have hc' := (card_le_card hc).trans (card_union_le u v)
    omega
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty]
    exact Nat.zero_le _

/-- Integer telescoping avoids any analytic estimate for the primes. -/
private theorem sieve_telescope {p q : ℕ} (h : 5 ≤ q) :
    6 * (p / q^3) + p/q ≤ p/(q-1) := by
  have hq : 0 < q := by omega
  have hh : 6*(q-1)*q ≤ q^3 := by
    have e : q - 1 + 1 = q := by omega
    nlinarith [Nat.mul_le_mul_right q (show 6*(q-1) ≤ q^2 by nlinarith)]
  have hb : 6*(q-1)*(p/q^3) ≤ p/q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    rw [Nat.mul_right_comm]
    exact (Nat.mul_le_mul_right _ hh).trans (Nat.mul_div_le _ _)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < q-1)).mpr
  calc
    _ = 6*(q-1)*(p/q^3) + (q-1)*(p/q) := by ring
    _ ≤ p/q + (q-1)*(p/q) := Nat.add_le_add_right hb _
    _ = q*(p/q) := by
      rw [Nat.add_comm, ← Nat.succ_mul, show (q - 1).succ = q by omega]
    _ ≤ p := Nat.mul_div_le p q

private theorem sieve_total {p : ℕ} {b : ℕ → Finset ℕ}
    (hb : ∀ q, 5 ≤ q → (b q).card ≤ 2 * (p/q^3 + 1))
    (r : ℕ) (hr : 5 ≤ r) :
    3 * (∑ q ∈ Ico 5 r, (b q).card) + p/(r-1) ≤ p/4 + 6*(r-5) := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    rw [sum_Ico_succ_top hr, Nat.succ_sub_one]
    have ht := sieve_telescope (p := p) hr
    have hu := hb r hr
    omega

/-- More than three quarters of the parameters 0 ≤ x < p yield distinct
cube-free four-cube sums above the proposed maximum, for every prime
p with 7373170279850 < 4p³. The witnesses have bases p+x, p-x, p, p. -/
theorem quantitative_cube_free_tail {p : ℕ} (hp : p.Prime) (hN : 7373170279850 < 4*p^3) :
    ∃ s : Finset ℕ, 3*p < 4*s.card ∧ ∀ n ∈ s, 7373170279850 < n ∧
      4*p^3 < n ∧ n < 10*p^3 ∧ (∀ q : ℕ, q.Prime → ¬ q^3 ∣ n) ∧ n ∉ S := by
  classical
  have hp' : 10985 < p := by
    by_contra! he
    have ht := Nat.pow_le_pow_left he 3
    omega
  let f := fun x : ℕ => 2*p*(2*p^2 + 3*x^2)
  let b := fun q : ℕ => (Ico 1 p).filter (fun x => q.Prime ∧ q^3 ∣ f x)
  have hb : ∀ q, 5 ≤ q → (b q).card ≤ 2 * (p/q^3 + 1) := by
    intro q h5
    apply sieve_local (fun x hx => (mem_Ico.mp (mem_filter.mp hx).1).2)
    intro x hx y hy
    obtain ⟨hx', hq, hdx⟩ := mem_filter.mp hx
    obtain ⟨hy', _, hdy⟩ := mem_filter.mp hy
    obtain ⟨hx1, hx2⟩ := mem_Ico.mp hx'
    obtain ⟨hy1, hy2⟩ := mem_Ico.mp hy'
    obtain ⟨_, _, hg, hqx⟩ := sieve_support hp hp' hx1 hx2 hq hdx
    obtain ⟨_, _, hg', hqy⟩ := sieve_support hp hp' hy1 hy2 hq hdy
    exact sieve_roots hq h5 hg hg' hqx hqy
  let r := p/13 + 1
  let bad := (Ico 5 r).biUnion b
  let good := Ico 1 p \ bad
  refine ⟨good.image f, ?_, ?_⟩
  · rw [card_image_of_injOn (injective_target hp.pos).injOn]
    have ht := sieve_total hb r (by unfold r; omega)
    have hc : bad.card ≤ ∑ q ∈ Ico 5 r, (b q).card := card_biUnion_le
    have hg : (Ico 1 p).card ≤ good.card + bad.card := card_le_card_sdiff_add_card
    rw [Nat.card_Ico] at hg
    have ht' := Nat.le_trans (Nat.le_add_right _ _) ht
    unfold r at ht' hc
    omega
  · intro n hn
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    obtain ⟨hx, hnb⟩ := mem_sdiff.mp hx
    obtain ⟨h1, h2⟩ := mem_Ico.mp hx
    obtain ⟨hl, hu⟩ := interval h1 h2
    refine ⟨lt_trans hN hl, hl, hu, ?_, four_cubes h2⟩
    intro q hq hd
    obtain ⟨h5, hq', _, _⟩ := sieve_support hp hp' h1 h2 hq hd
    exact hnb (mem_biUnion.mpr ⟨q, mem_Ico.mpr ⟨h5, Nat.lt_succ_of_le hq'⟩,
      mem_filter.mpr ⟨hx, hq, hd⟩⟩)

/-- In particular, the covered cube-free integers are unbounded. -/
theorem unbounded_cube_free_tail (B : ℕ) :
    ∃ n : ℕ, B < n ∧ 7373170279850 < n ∧ (∀ q : ℕ, q.Prime → ¬ q^3 ∣ n) ∧ n ∉ S := by
  obtain ⟨p, hp', hp⟩ := Nat.exists_infinite_primes (B + 12262)
  have hN' := Nat.pow_le_pow_left (show 12262 ≤ p by omega) 3
  obtain ⟨s, hc, hs⟩ := quantitative_cube_free_tail hp (by omega)
  obtain ⟨n, hn⟩ := card_pos.mp (by omega : 0 < s.card)
  obtain ⟨hl, hp3, _, hcf, hns⟩ := hs n hn
  have hle : p ≤ p^3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
  exact ⟨n, by omega, hl, hcf, hns⟩

/-- The family counted above can be removed without any distribution
hypothesis. The representation also works for composite centres. -/
theorem H1_of_outside (h : ∀ n : ℕ, 7373170279850 < n →
    (∀ p : ℕ, p.Prime → ¬ p^3 ∣ n) →
    (¬ ∃ t x : ℕ, x < t ∧ n = 2*t*(2*t^2 + 3*x^2)) → n ∉ S) : H1 := by
  intro n hn cf
  by_cases hs : ∃ t x : ℕ, x < t ∧ n = 2*t*(2*t^2 + 3*x^2)
  · obtain ⟨t,x,hx,rfl⟩ := hs
    exact four_cubes hx
  · exact h n hn cf hs

/-- Split a cube into two, balancing the loss by moving the other two cubes
in opposite directions. The condition on z is a binary quadratic equation
once A + B is prescribed. The multiplier A + B need not be prime. -/
theorem split_cube_pair {u v A B z : ℕ}
    (hu : 0 < u) (huv : u ≤ 2*v) (ha : 0 < A) (hb : 0 < B) (hne : A ≠ B)
    (hz : 2*v*z^2 = u^3*A*B) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a^3 + b^3 + c^3 + d^3 = (u^3 + 2*v^3)*(A+B)^3 := by
  have hv : 0 < v := by omega
  have h1 : 4*A*B < (A+B)^2 := by
    zify at hne ⊢
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have h2 : z < v*(A+B) := by
    have h3 : 2*v*z^2 < 2*v*(v*(A+B))^2 := by
      calc
        2*v*z^2 = u^3*A*B := hz
        _ ≤ (2*v)^3*A*B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left huv 3))
        _ = (2*v^3)*(4*A*B) := by ring
        _ < (2*v^3)*(A+B)^2 := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
        _ = _ := by ring
    by_contra! h
    exact h3.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
  refine ⟨u*A, u*B, v*(A+B)+z, v*(A+B)-z, by positivity, by positivity,
    by positivity, Nat.sub_pos_of_lt h2, ?_⟩
  zify [h2.le] at hz ⊢
  linear_combination 3 * ((A : ℤ)+B) * hz

/-- A small norm divisible by p. Apply the pigeonhole principle to
(i,j) ↦ i + r*j mod p on the square 0 ≤ i,j ≤ ⌊√p⌋, where r² = -D. -/
private theorem small_norm {p D : ℕ} (hp : p.Prime) (hd : 0 < D) (hdp : D < p)
    (hs : IsSquare (-(D : ZMod p))) :
    ∃ x y k : ℕ, 0 < x ∧ 0 < y ∧ 0 < k ∧ k ≤ D ∧ x^2 + D*y^2 = p*k := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := hs
  have hsq : p.sqrt^2 < p := by
    refine lt_of_le_of_ne (by simpa only [sq] using Nat.sqrt_le p) ?_
    intro he
    have hpos : 0 < p.sqrt := Nat.pos_of_ne_zero (by
      intro h
      rw [h] at he
      exact hp.ne_zero (by simpa using he.symm))
    have hdiv : p ∣ p.sqrt := hp.dvd_of_dvd_pow (by rw [he] : p ∣ p.sqrt^2)
    exact (Nat.sqrt_lt_self hp.one_lt).not_ge (Nat.le_of_dvd hpos hdiv)
  let f : Fin p.sqrt.succ × Fin p.sqrt.succ → ZMod p := fun ij ↦
    (ij.1.val : ZMod p) + r*ij.2.val
  obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p)
  let x := ((i.1.val : ℤ) - j.1.val).natAbs
  let y := ((i.2.val : ℤ) - j.2.val).natAbs
  have hx : x^2 < p := lt_of_le_of_lt (Nat.pow_le_pow_left (by unfold x; omega) 2) hsq
  have hy : y^2 < p := lt_of_le_of_lt (Nat.pow_le_pow_left (by unfold y; omega) 2) hsq
  have nontriv : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! he
    unfold x y at he
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hv : p ∣ x^2 + D*y^2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hsquare (a b : ℕ) :
        (((a : ℤ) - b).natAbs : ZMod p)^2 = ((a : ZMod p) - b)^2 := by
      have ht := congrArg (fun z : ℤ ↦ (z : ZMod p)) (Int.natAbs_sq ((a : ℤ)-b))
      simpa only [Int.cast_pow, Int.cast_natCast, Int.cast_sub] using ht
    have hdiff : (i.1.val : ZMod p) - j.1.val = -r*(i.2.val - (j.2.val : ZMod p)) := by
      unfold f at hij
      linear_combination hij
    unfold x y
    push_cast
    rw [hsquare, hsquare, hdiff, mul_pow, neg_sq, sq r, ← hr]
    ring
  have hx0 : 0 < x := by
    by_contra! h
    have he : x = 0 := by omega
    rw [he, zero_pow (by decide : 2 ≠ 0), zero_add] at hv
    have hy0 := Nat.pos_of_ne_zero (nontriv.resolve_left (by simp [he]))
    exact hy.not_ge (Nat.le_of_dvd (pow_pos hy0 2)
      ((hp.dvd_mul.mp hv).resolve_left (Nat.not_dvd_of_pos_of_lt hd hdp)))
  have hy0 : 0 < y := by
    by_contra! h
    have he : y = 0 := by omega
    rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hv
    exact hx.not_ge (Nat.le_of_dvd (pow_pos hx0 2) hv)
  obtain ⟨k, hk⟩ := hv
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left (show 0 < p*k by rw [← hk]; positivity)
  refine ⟨x,y,k,hx0,hy0,hk0,?_,hk⟩
  have hlt : p*k < p*(D+1) := by
    rw [← hk]
    nlinarith only [hx, Nat.mul_le_mul_left D hy.le]
  exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left hp.pos).mp hlt)

private theorem split_two {p : ℕ} (hp : p.Prime) (h : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ p = x^2 + 2*y^2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by have := hp.two_le; omega
  have hs : IsSquare (-((2 : ℕ) : ZMod p)) := by
    simpa using (ZMod.exists_sq_eq_neg_two_iff hp2.ne').mpr h
  obtain ⟨x,y,k,hx,hy,hk,hk2,he⟩ := small_norm hp (by decide) hp2 hs
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact ⟨x,y,hx,hy,by omega⟩
  · obtain ⟨u, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ x^2)
    exact ⟨y,u,hy,by omega,by nlinarith only [he]⟩

private theorem split_one {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ p = x^2 + y^2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hs : IsSquare (-((1 : ℕ) : ZMod p)) := by
    rw [Nat.cast_one, FiniteField.isSquare_neg_one_iff, ZMod.card, h]
    decide
  obtain ⟨x,y,k,hx,hy,hk,hk1,he⟩ := small_norm hp (by decide) hp.one_lt hs
  rw [show k = 1 by omega, one_mul, mul_one] at he
  exact ⟨x,y,hx,hy,he.symm⟩

private theorem split_three {p : ℕ} (hp : p.Prime) (h : p % 3 = 1) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ p = x^2 + 3*y^2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 < p := by have := hp.two_le; omega
  have hp2 : p ≠ 2 := by omega
  have hmod : (p : ZMod 3) = 1 := by rw [← ZMod.natCast_mod, h, Nat.cast_one]
  have hs : IsSquare (-((3 : ℕ) : ZMod p)) := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hleg : legendreSym 3 p = 1 := by
      rw [legendreSym.eq_one_iff' 3 (by simp [hmod] : (p : ZMod 3) ≠ 0), hmod]
      exact ⟨1, by simp⟩
    have hn : (((-1 * ((3 : ℕ) : ℤ)) : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_natCast, neg_one_mul,
        neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hp3
    have hsym : legendreSym p (-1 * ((3 : ℕ) : ℤ)) = 1 := by
      rw [legendreSym.mul, legendreSym.at_neg_one hp2,
        ZMod.χ₄_eq_neg_one_pow (hp.mod_two_eq_one_iff_ne_two.mpr hp2),
        legendreSym.quadratic_reciprocity' (by decide : 3 ≠ 2) hp2, hleg,
        show 3 / 2 = 1 by decide, one_mul, mul_one, ← mul_pow]
      simp
    simpa using (legendreSym.eq_one_iff p hn).mp hsym
  obtain ⟨x,y,k,hx,hy,hk,hk3,he⟩ := small_norm hp (by decide) hp3 hs
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
  · exact ⟨x,y,hx,hy,by omega⟩
  · have hm := congrArg (fun n : ℕ ↦ (n : ZMod 3)) he
    have hx2 : (x : ZMod 3)^2 = 2 := by
      simpa [hmod, show (3 : ZMod 3) = 0 by decide] using hm
    exact False.elim ((by decide : ∀ t : ZMod 3, t^2 ≠ 2) _ hx2)
  · obtain ⟨u, rfl⟩ := Nat.prime_three.dvd_of_dvd_pow (by omega : 3 ∣ x^2)
    exact ⟨y,u,hy,by omega,by nlinarith only [he]⟩

/-- Three residue tests provide explicit split certificates for six small
cores. No bound on p and no assumption that m belongs to S is needed. -/
theorem prime_split_certificate {m p : ℕ} (hp : p.Prime)
    (h : (m = 3 ∧ (p % 8 = 1 ∨ p % 8 = 3)) ∨
         ((m = 10 ∨ m = 17) ∧ p % 4 = 1) ∨
         ((m = 43 ∨ m = 62 ∨ m = 433) ∧ p % 3 = 1)) :
    ∃ u v A B z : ℕ, m = u^3 + 2*v^3 ∧ p = A+B ∧
      0 < u ∧ u ≤ 2*v ∧ 0 < A ∧ 0 < B ∧ 2*v*z^2 = u^3*A*B := by
  have half (x y : ℕ) (he : x^2 % 2 = 0 ∨ y^2 % 2 = 0) : ∃ w : ℕ, x*y = 2*w := by
    rcases he with h | h
    · exact dvd_mul_of_dvd_left (Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)) _
    · exact dvd_mul_of_dvd_right (Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)) _
  rcases h with ⟨rfl, h⟩ | ⟨hm,h⟩ | ⟨hm,h⟩
  · obtain ⟨x,y,hx,hy,he⟩ := split_two hp h
    exact ⟨1,1,x^2,2*y^2,x*y,rfl,he,by decide,by decide,by positivity,by positivity,by ring⟩
  · obtain ⟨x,y,hx,hy,he⟩ := split_one hp h
    rcases hm with rfl | rfl
    · exact ⟨2,1,x^2,y^2,2*(x*y),rfl,he,by decide,by decide,by positivity,by positivity,by ring⟩
    · obtain ⟨w,hw⟩ := half x y (by omega)
      exact ⟨1,2,x^2,y^2,w,rfl,he,by decide,by decide,by positivity,by positivity,
        by nlinarith only [congrArg (fun a : ℕ ↦ a^2) hw]⟩
  · obtain ⟨x,y,hx,hy,he⟩ := split_three hp h
    have hp' : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
    obtain ⟨w,hw⟩ := half x y (by omega)
    have hw' := congrArg (fun a : ℕ ↦ a^2) hw
    rcases hm with rfl | rfl | rfl
    · exact ⟨3,2,x^2,3*y^2,9*w,rfl,he,by decide,by decide,by positivity,by positivity,
        by nlinarith only [hw']⟩
    · exact ⟨2,3,x^2,3*y^2,2*(x*y),rfl,he,by decide,by decide,by positivity,by positivity,by ring⟩
    · exact ⟨1,6,x^2,3*y^2,w,rfl,he,by decide,by decide,by positivity,by positivity,
        by nlinarith only [hw']⟩

/-- To prove H2 it suffices to rule out the remaining exceptions after
removing the residue classes above and all other split certificates. -/
theorem H2_of_unsplit (h : ∀ m p : ℕ, m ∈ S → m ≤ 7373170279850 →
    (∀ q : ℕ, q.Prime → ¬ q^3 ∣ m) → p.Prime → p ≠ 2 → 7373170279850 < m*p^3 →
    ¬ ((m = 3 ∧ (p % 8 = 1 ∨ p % 8 = 3)) ∨
       ((m = 10 ∨ m = 17) ∧ p % 4 = 1) ∨
       ((m = 43 ∨ m = 62 ∨ m = 433) ∧ p % 3 = 1)) →
    ¬ (∃ u v A B z : ℕ, m = u^3 + 2*v^3 ∧ p = A+B ∧
      0 < u ∧ u ≤ 2*v ∧ 0 < A ∧ 0 < B ∧ 2*v*z^2 = u^3*A*B) → m*p^3 ∉ S) : H2 := by
  intro m p hm hle hcf hp hp2 hbig
  have rep : ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a^3 + b^3 + c^3 + d^3 = m*p^3 := by
    by_cases hs : ∃ u v A B z : ℕ, m = u^3 + 2*v^3 ∧ p = A+B ∧
        0 < u ∧ u ≤ 2*v ∧ 0 < A ∧ 0 < B ∧ 2*v*z^2 = u^3*A*B
    · obtain ⟨u,v,A,B,z,em,ep,hu,huv,ha,hb,hz⟩ := hs
      have hodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
      rw [em, ep]
      exact split_cube_pair hu huv ha hb (by omega) hz
    · by_contra hn
      exact h m p hm hle hcf hp hp2 hbig (fun hr ↦ hs (prime_split_certificate hp hr)) hs
        ⟨Nat.mul_pos hm.1 (pow_pos hp.pos _), hn⟩
  obtain ⟨a,b,c,d,ha,hb,hc,hd,he⟩ := rep
  exact ⟨a,b,c,d,ha,hb,hc,hd,he,primitive_representation hp hm ha hb hc hd he⟩

private theorem check_small : ∀ a b c d : Fin 7,
    let s := (a.val+1)^3 + (b.val+1)^3 + (c.val+1)^3 + (d.val+1)^3
    s ≠ 3 ∧ s ≠ 10 ∧ s ≠ 17 ∧ s ≠ 43 ∧ s ≠ 62 ∧ s ≠ 433 := by
  decide +kernel

theorem six_cores {m : ℕ} (hm : m = 3 ∨ m = 10 ∨ m = 17 ∨ m = 43 ∨ m = 62 ∨ m = 433) :
    m ∈ S ∧ ∀ p : ℕ, p.Prime → ¬p^3 ∣ m := by
  have hlt (a : ℕ) (ha : a^3 ≤ m) : a < 8 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,he⟩
    have h1 := hlt a (by omega)
    have h2 := hlt b (by omega)
    have h3 := hlt c (by omega)
    have h4 := hlt d (by omega)
    have h := check_small ⟨a-1,by omega⟩ ⟨b-1,by omega⟩ ⟨c-1,by omega⟩ ⟨d-1,by omega⟩
    simp only [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb,
      Nat.sub_add_cancel hc, Nat.sub_add_cancel hd] at h
    omega
  · intro p hp hd
    have h := hlt p (Nat.le_of_dvd (by omega) hd)
    have h2 := hp.two_le
    rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- In the certificate for t = 141 + 2i, a small entry r means to scale
the earlier representation at t/r. A large entry gives four positive
bases as little-endian 15-bit digits. Both branches are kernel checked. -/
private theorem cube_block (lo hi : ℕ) (rows : List ℕ)
    (hlen : hi = lo + rows.length)
    (test : (rows.zipIdx lo).all (fun z =>
      let w := z.1
      let t := 141 + 2*z.2
      if w < 140 then decide (1 < w ∧ t % w = 0 ∧ 141 ≤ t/w)
      else
        let a := w % 32768
        let b := w / 32768 % 32768
        let c := w / 1073741824 % 32768
        let d := w / 35184372088832
        decide (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
          a^3+b^3+c^3+d^3 = t^3)) = true) :
    ∀ i, lo ≤ i → i < hi →
      (∀ j : ℕ, 141 ≤ j → j % 2 = 1 → j < 141 + 2*i → j^3 ∉ S) →
      (141 + 2*i)^3 ∉ S := by
  intro i lil lt ih bad
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le lil
  have hk : k < (rows.zipIdx lo).length := by rw [List.length_zipIdx]; omega
  have h := List.all_eq_true.mp test _ (List.getElem_mem hk)
  rw [List.getElem_zipIdx] at h
  dsimp only at h
  split at h
  · obtain ⟨hw, dv, lower⟩ := of_decide_eq_true h
    let t := 141 + 2*(lo+k)
    let r := rows[k]
    have he : r * (t/r) = t := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero dv)
    have odd : t/r % 2 = 1 := by
      by_contra hn
      have ev : t/r % 2 = 0 := by omega
      have e : t % 2 = 0 := by
        conv => lhs; rw [← he, Nat.mul_mod, ev, mul_zero]
        rfl
      unfold t at e
      omega
    have sm : t/r < t := Nat.div_lt_self (by unfold t; omega) hw
    apply ih (t/r) lower odd sm
    refine ⟨pow_pos (lt_of_lt_of_le (by decide : 0 < 141) lower) 3, ?_⟩
    rintro ⟨a,b,c,d,ha,hb,hc,hd,eq⟩
    have hr : 0 < r := Nat.zero_lt_of_lt hw
    refine bad.2 ⟨a*r,b*r,c*r,d*r,Nat.mul_pos ha hr,Nat.mul_pos hb hr,
      Nat.mul_pos hc hr,Nat.mul_pos hd hr,?_⟩
    change _ = t^3
    rw [← he, mul_pow r, ← eq]
    ring
  · obtain ⟨ha,hb,hc,hd,eq⟩ := of_decide_eq_true h
    exact bad.2 ⟨_,_,_,_,ha,hb,hc,hd,eq⟩

private theorem glue_blocks (a b c : ℕ)
    (l : ∀ i, a ≤ i → i < b →
      (∀ j : ℕ, 141 ≤ j → j % 2 = 1 → j < 141 + 2*i → j^3 ∉ S) → (141 + 2*i)^3 ∉ S)
    (r : ∀ i, b ≤ i → i < c →
      (∀ j : ℕ, 141 ≤ j → j % 2 = 1 → j < 141 + 2*i → j^3 ∉ S) → (141 + 2*i)^3 ∉ S) :
    ∀ i, a ≤ i → i < c →
      (∀ j : ℕ, 141 ≤ j → j % 2 = 1 → j < 141 + 2*i → j^3 ∉ S) → (141 + 2*i)^3 ∉ S := by
  intro i ha hc
  exact if h : i < b then l i ha h else r i (le_of_not_gt h) hc

/- All 9662 odd bases in the required interval. Of these, 2755 use
direct witnesses and 6907 use divisibility by an earlier base. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem odd_cube_band {t : ℕ} (lo : 141 ≤ t) (hi : t ≤ 19463) (odd : t % 2 = 1) :
    t^3 ∉ S := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have cover : ∀ i, 0 ≤ i → i < 9662 →
        (∀ j : ℕ, 141 ≤ j → j % 2 = 1 → j < 141 + 2*i → j^3 ∉ S) → (141 + 2*i)^3 ∉ S :=
      (glue_blocks 0 4831 9662
      (glue_blocks 0 2415 4831
      (glue_blocks 0 1207 2415
      (glue_blocks 0 603 1207
      (glue_blocks 0 301 603
      (glue_blocks 0 150 301
      (cube_block 0 150 [
        1266711484301446, 844483985997964, 1970386040684683, 105630425776269, 1477793020805266, 879661915963541,
        1583366538330259, 809282434138266, 738914763735196, 492670330241175, 914848435634335, 35242354180257,
        387074264105124, 1477791946277029, 633392786014373, 2181511600832675, 1442671999156382,
        1653724544270508, 2287069012459688, 1477806979023024, 1900046288584876, 950024217591990,
        1407441455841462, 1829693650403503, 1583383717281975, 2638912733216950, 1724122280624314,
        1231538922782910, 2427804352610494, 2603770236338356, 387094665199815, 950053208785096,
        1055643906375875, 1266679272046798, 2955626842554553, 211160993497298, 2075988548780235,
        1477845633859792, 70424578785496, 1794511425863890, 2498166654206168, 1477788725117150,
        1864839367655646, 2744470143959260, 914875279376610, 2216724964638942, 2568538619838692,
        1266735106425062, 738997442183395, 1125983658934508, 1337058753052912, 1900036625039599,
        1266707189498099, 1266722221261044, 738997442150640, 1653763200024822, 1301877601927420,
        1231526038569213, 2674125023281400, 1372262453281025, 2603726214398208, 2533384313897215,
        1829676470796549, 2955580671492357, 1407505880744196, 3201897045819653, 598227741081870,
        1794475991466257, 738936238899476, 2322248014987540, 633431440556308, 2111182585299220, 738955565891867,
        1794479212396829, 3764873843605777, 281572687413536, 3764870622642454, 2638918101795107,
        1688962604204324, 2568548285382950, 3588922991771940, 844492576588078, 2603724067340589,
        668572863136050, 1618538025517364, 3905619922911526, 3096329972908338, 3201883089076532,
        3201924964483377, 1196405016691000, 3694475035607352, 1653722397770050, 1864868358783298,
        2111178290987330, 2568570833076548, 563056254320968, 1688949719630154, 1477974483337518,
        2216706711388494, 2638948167680333, 2955663349547334, 2850073726648655, 1724100804477272,
        4011145120809298, 2427851598135639, 2779693170688345, 3201942142648661, 2427832270913887,
        633396007436644, 3800048552247646, 1935257504186725, 738984557445480, 1864831851626860,
        2498191350825324, 2674125022527853, 3659312136913259, 1301918405263731, 2287062570762613,
        1864929561543025, 140898549760371, 1583371906122108, 2322363979891056, 35287451337087, 2709336237572477,
        2287074381169027, 1653740650824070, 2040762301186440, 1477926164726144, 2603866873561464,
        1477818790936974, 2779700688814475, 3412990394237327, 2216704563937683, 3448213420704144,
        1442740718338447, 2955648317391251, 739035022885270, 2779685655839131, 3377941312569736,
        1231536775627170, 739079046365591, 3, 2709287919550887, 3483413900624290, 3, 1689030250168742,
        5137083685274017, 3, 1618606744535474, 2216686309671350] (by decide +kernel) (by decide +kernel))
      (cube_block 150 301 [
        3, 1477829527437754, 2990790815252921, 3, 4644480998310329, 3307437277643200, 3, 3800066807235007,
        2955594631774662, 3, 2568554727342539, 1794544712057291, 3, 4538937545916875, 2040775186481620, 3,
        739031801889236, 2357569826652622, 3, 2639032992039380, 1407465078948320, 3, 3940812885524957,
        1477905763271138, 3, 3342696811463139, 2779767259103715, 3, 914915007955439, 3096324602233329, 3,
        2885246287544820, 738969524666872, 3, 2709296510992891, 2216702414914046, 3, 3237171614188024,
        3413024753713665, 3, 3659373342130687, 3201960396521988, 3, 2603758425965069, 5242640020767240, 3,
        3026041758351886, 6157458392678920, 3, 3518593977123350, 1618606745092635, 3, 2709350197690909,
        5453788128870934, 3, 1900130040513058, 1548213303673384, 3, 2463027380388395, 2674147572548140, 3,
        703792668574258, 2146394874249778, 3, 3800107608965681, 5700056183308849, 3, 1794504982168126,
        1935305822863933, 3, 2744466923225668, 914901048721990, 3, 5172307782599233, 3518574648525386, 3,
        3166760994636364, 2568588011536977, 3, 3272249686000213, 1829692575351384, 3, 1442733202965081,
        1935391721423443, 3, 1548250884899425, 4468638594728539, 3, 5911163493712478, 3201956103586406, 3,
        4503762837930602, 774168929239664, 3, 4890795226792559, 2498191350563446, 3, 3448312206590576,
        4222257794810490, 3, 5066752518357625, 3976028393505405, 3, 5981650348212847, 5488970353377920, 3,
        2709385631892104, 1900137556837003, 3, 2181540591534738, 2146351925822100, 3, 2287167795692181,
        4855602265031318, 3, 3166832934257302, 2603808891110046, 3, 2955650464645794, 3483393500152484, 3,
        2322313514156713, 3377852194390698, 3, 4292626541478574, 4046353114858160, 3, 3025992366785205,
        5664861074227891, 3, 5805707015160490, 3905698305540791, 3, 6826047358730930, 4327925804171963, 3,
        2463149786563265, 5, 3, 7388961882931903, 2850022188581584, 3, 5, 4187095971627732, 3, 5172278793077462,
        3201922815558363, 3, 5066791174275800, 1794525384016610, 3] (by decide +kernel) (by decide +kernel)))
      (glue_blocks 301 452 603
      (cube_block 301 452 [
        4327956941406939, 5, 3, 4292648015659754, 2568613781340909, 3, 5, 3096465262412526, 3, 1583529747022579,
        2814928009921272, 3, 4081566480237307, 3307436203082496, 3, 4644555085939455, 5, 3, 4187085237289736,
        4046392844485385, 3, 5, 4433572335289088, 3, 1266768392454934, 4996413839246098, 3, 4574184196965143,
        4574207816434456, 3, 3694593145471773, 5, 3, 1900167620690725, 6861320854831889, 3, 5, 2885236624491312,
        3, 7177974831776541, 4855605483733812, 3, 5911204296753970, 4820491981914934, 3, 3025977332663104, 5, 3,
        915115797611322, 1724296226800450, 3, 5, 2040864307512141, 3, 6403823082439497, 5524170830578511, 3,
        2111260968682326, 6685281953612626, 3, 1900246004368214, 5, 3, 3659386226443105, 2463074625946469, 3, 5,
        4644617364898660, 3, 5594538503537515, 2744513093501810, 3, 3272400008938353, 3694544829645686, 3,
        2709490858263412, 5, 3, 2814918347096961, 6192824227660656, 3, 5, 6896475158774651, 3, 1337296050258823,
        7353785024447368, 3, 4855625884795794, 3202065624368015, 3, 1689153729659794, 5, 3, 3131656077050780,
        2076017541579682, 3, 5, 3483514831733667, 3, 4679749124686760, 6333412466721704, 3, 6544571309491114,
        6791027271664535, 3, 3202028043666356, 5, 3, 3061177810944958, 6439089060873138, 3, 5, 3518745375146942,
        3, 8128026969899949, 3272269013517260, 3, 4679681476592591, 2955702004450256, 3, 6157582945158092, 5, 3,
        3237353075147724, 8409365581202386, 3, 5, 5101900387091426, 3, 7, 6861224216298467, 3, 6122330927301609,
        2005805562725354, 3, 1196534939943920, 5, 3, 4574174531126264, 6227881899230198, 3, 5, 3413024753026050,
        3, 2744706368472062, 141053168583681, 3, 3694602808787977, 4890860722586635, 3, 7] (by decide +kernel) (by decide +kernel))
      (cube_block 452 603 [
        5, 3, 5665081195791367, 6474315309614090, 3, 5, 7, 3, 6087235674833946, 6298263524869153, 3,
        5735245925254184, 4116781991199786, 3, 4855728968074282, 5, 3, 5242776387683375, 5101943333487670, 3, 5,
        10133444910613550, 3, 1161381706269757, 3940955692729406, 3, 4538994456265798, 7, 3, 6790924192220228,
        5, 3, 8303782397674573, 1090880891847766, 3, 5, 6474213303190614, 3, 3589038955103326, 4116765882582113,
        3, 7, 7811197971924064, 3, 10872375776576599, 5, 3, 3659325021979762, 7, 3, 5, 9113065906570352, 3,
        6650141605332088, 5207598455882874, 3, 2850142446978179, 4152008239514755, 3, 5453848259265670, 5, 3, 7,
        6227924848575628, 3, 5, 2990825175418008, 3, 6087186283267223, 7, 3, 3483493357454496, 3413031198229668,
        3, 6157521744135332, 5, 3, 2287200009847981, 3201991535297711, 3, 5, 8339059110020267, 3, 7,
        6650069669119160, 3, 4644570120717502, 2322559401297080, 3, 11892737607304365, 5, 3, 1126077074703564,
        7107467576968395, 3, 5, 5489085245293774, 3, 7916755377128659, 3201936776692954, 3, 3975974709462238,
        2674185152496864, 3, 7, 5, 3, 5348388556899554, 5559341248054506, 3, 5, 7, 3, 3976044502353141,
        9077886901617904, 3, 4292643720955132, 1372521224963321, 3, 5981707255678202, 5, 3, 4644480999261448,
        2920590647788807, 3, 5, 35416300356879, 3, 4679772744451346, 8690853441209615, 3, 10274173806019856, 7,
        3, 3483425710179616, 5, 3, 5489037998654755, 3694672602858788, 3, 5, 6790818967520555, 3,
        2709610043966760, 4151898717750580, 3, 7, 4327891444827449, 3, 3941099572135217, 5] (by decide +kernel) (by decide +kernel))))
      (glue_blocks 603 905 1207
      (glue_blocks 603 754 905
      (cube_block 603 754 [
        3, 8972353114572092, 7, 3, 5, 8620507248166212, 3, 6650070739813710, 12033484753569088, 3,
        5700245166294350, 3659567688353104, 3, 8444691684689230, 5, 3, 7, 10590827785946459, 3, 5,
        2533747238208860, 3, 739272319731046, 7, 3, 9288962002290028, 7811240915273073, 3, 5946677505787238, 5,
        3, 8233481302345081, 5981627798881663, 3, 5, 3694537312634248, 3, 7, 2498444753339785, 3,
        5418714351732110, 9113129256355211, 3, 7072291793372566, 5, 3, 9429810086249873, 7740975252309398, 3, 5,
        11188985738855835, 3, 8550069783201190, 10907591291700637, 3, 3976001553171888, 4011348060538286, 3, 7,
        5, 3, 6896381742712250, 11118712556586414, 3, 5, 7, 3, 4820589691930052, 8374262811690434, 3,
        5031521977763278, 4151928781997520, 3, 9605751272080840, 5, 3, 3483441817585114, 4925980671608284, 3, 5,
        9992690245141978, 3, 12314987655824848, 4679829655389669, 3, 9183500146279908, 7, 3, 4890855357515249,
        5, 3, 8761179238041076, 5277821169665530, 3, 5, 7635371670701562, 3, 3729833354233346,
        10661329680434678, 3, 7, 3940840801732108, 3, 7142855957480967, 5, 3, 10098397976233479, 7, 3, 5,
        8127953952212504, 3, 5840884940506656, 11, 3, 5418630601147943, 3237488366781979, 3, 8444557465814570,
        5, 3, 7, 1372400965060150, 3, 5, 352055248160316, 3, 8198325919614522, 7, 3, 3589226862216767,
        7635247118157382, 3, 12561307243316795, 5, 3, 3764985514395217, 10133485709329996, 3, 5,
        5559528077493844, 3, 7, 5840847359477343, 3, 5137100861769316, 11, 3, 6826181577377379, 5, 3] (by decide +kernel) (by decide +kernel))
      (cube_block 754 905 [
        6403839188043374, 3026066453661298, 3, 5, 7177947991377524, 3, 11, 6896605082912372, 3,
        8655754966468219, 4679886560429696, 3, 7, 5, 3, 11540902472222339, 9957735655900795, 3, 5, 7, 3,
        5453878322267800, 2955801862342298, 3, 4644535758423712, 10063057909352093, 3, 7283398030624420, 5, 3,
        11048255762532005, 8303915547461286, 3, 5, 4327880706131636, 3, 8057591650518707, 2357571974858426, 3,
        11, 7, 3, 9464971904091838, 5, 3, 7142835556714180, 9218636208047814, 3, 5, 6896363492574929, 3,
        5559499087283922, 14250176432735942, 3, 7, 3976239921661657, 3, 5066863114553056, 5, 3,
        6509476058695396, 7, 3, 5, 7811447074522852, 3, 3166917760026354, 6509569473283822, 3, 3659627817207539,
        4890898305877755, 3, 11, 5, 3, 7, 10063136293324545, 3, 5, 5418581209515790, 3, 10520488036992780, 7, 3,
        9359439186429714, 3800303028242198, 3, 11435516859483914, 5, 3, 10133532954494748, 6439087985035043, 3,
        5, 11, 3, 7, 3307617668007729, 3, 11505794339505960, 9605627786397493, 3, 11259459710977841, 5, 3, 11,
        985396494632772, 3, 5, 12314927517239106, 3, 4503884171085645, 9605774893549384, 3, 8937267525879629,
        9817017489164102, 3, 7, 5, 3, 1302294214838105, 3237300462356320, 3, 5, 7, 3, 5559330508539756, 11, 3,
        3940987903477616, 4785475111356272, 3, 4609442654422903, 5, 3, 8163179125966713, 1935441112696703, 3, 5,
        9324377224644475, 3, 5981812483262339, 10907574108751749, 3, 13, 7, 3, 4011514490488718, 5, 3,
        6509469617194905] (by decide +kernel) (by decide +kernel)))
      (glue_blocks 905 1056 1207
      (cube_block 905 1056 [
        5770424931256222, 3, 5, 3202078509860771, 3, 1548353965066152, 13, 3, 7, 11, 3, 5981546192963508, 5, 3,
        6579806146070456, 7, 3, 5, 7846756006889391, 3, 11, 12244552334378945, 3, 12842751084922818,
        12455695068923846, 3, 15587335048890294, 5, 3, 7, 12068891388020677, 3, 5, 12385415449675732, 3,
        5137479892240345, 7, 3, 5735383367878632, 8585437768255461, 3, 8303804949530606, 5, 3, 1548360407517174,
        13, 3, 5, 4152105949956092, 3, 7, 3448426021455874, 3, 11, 35500052219913, 3, 9816809183512586, 5, 3,
        6861458294540300, 11013088572508177, 3, 5, 8866797853181977, 3, 8198452624033816, 6650173821192224, 3,
        4011519858608159, 3835456263456806, 3, 7, 5, 3, 1970643739379761, 11, 3, 5, 7, 3, 9359489656653880,
        8690971551696955, 3, 16361274194561075, 13, 3, 11, 5, 3, 10731682317437001, 3483688777287758, 3, 5,
        10590866440292436, 3, 9711373108447316, 12561208461527128, 3, 10203908144728156, 7, 3,
        11576077180733538, 5, 3, 9570712926783587, 6896430062536815, 3, 5, 11, 3, 13, 7037223385434234, 3, 7,
        3202033411098754, 3, 7318803590383745, 5, 3, 11, 7, 3, 5, 13, 3, 7248258754119831, 11822352755951764, 3,
        2885446004672669, 8374215565150366, 3, 3026379987749021, 5, 3, 7, 6579771790297259, 3, 5,
        12772317916760236, 3, 11083459467774129, 7, 3, 7776319613307058, 5313312635455673, 3, 12420466676271293,
        5, 3, 13, 4433483214489802] (by decide +kernel) (by decide +kernel))
      (cube_block 1056 1207 [
        3, 5, 7072417422051534, 3, 7, 4855969486014671, 3, 6298504042023124, 105820478015708, 3,
        2780021736638684, 5, 3, 7846400594643173, 6720428746574056, 3, 5, 8057776338831589, 3, 6580133637556452,
        1935478695069939, 3, 9605864011991280, 11, 3, 7, 5, 3, 4152139235330306, 5313064602405126, 3, 5, 7, 3,
        11, 7178141263825163, 3, 13, 9605659999996182, 3, 7670865282861325, 5, 3, 10239102176594205,
        9606013267675411, 3, 5, 10555756164253988, 3, 6825993671772462, 13, 3, 4398309577951540, 7, 3,
        8409539525183797, 5, 3, 5137305947932990, 11365055777573178, 3, 5, 17240893153151290, 3,
        18753890955856183, 10063173879368009, 3, 7, 7600134682610003, 3, 8163127590586710, 5, 3,
        11224219498547546, 7, 3, 5, 14285297453631839, 3, 1337562337970531, 14707639841196384, 3,
        8198658782333280, 10309363553274223, 3, 14003824626567535, 5, 3, 7, 11, 3, 5, 5946411212900740, 3,
        4820603648674183, 7, 3, 10942880894519685, 16818646335818116, 3, 11, 5, 3, 5630055736281491,
        12455791709817236, 3, 5, 7107461135403426, 3, 7, 15411390631840153, 3, 6368754678991274,
        6157660253718956, 3, 13, 5, 3, 12315055297071536, 2709605747296696, 3, 5, 11, 3, 2955973661952448,
        4152299220076992, 3, 4327953719331274, 13, 3, 7, 5, 3, 11, 9535453389588947, 3, 5, 7, 3,
        1970611526306274, 17, 3, 9535322395412966, 10098431260723684, 3, 5700212953221613, 5, 3,
        9183489410763250, 6755605605222902, 3] (by decide +kernel) (by decide +kernel)))))
      (glue_blocks 1207 1811 2415
      (glue_blocks 1207 1509 1811
      (glue_blocks 1207 1358 1509
      (cube_block 1207 1358 [
        5, 9394518333852155, 3, 13, 11, 3, 17, 7, 3, 10590837450082826, 5, 3, 3659460312664594, 845108904266248,
        3, 5, 13, 3, 7389352725645844, 8233466267077151, 3, 7, 8937549923224087, 3, 9851988183419432, 5, 3,
        3131909480253996, 7, 3, 5, 11752080650996273, 3, 16502327368485404, 7846596016278074, 3,
        11857577931082301, 11, 3, 16396554124855866, 5, 3, 7, 1724329511782992, 3, 5, 8585697613548104, 3, 11,
        7, 3, 11576141602261595, 10274204952201823, 3, 6122425419860581, 5, 3, 17, 8761412241984105, 3, 5,
        15657540584475243, 3, 7, 2076449184025204, 3, 10098233698912892, 6157620528024191, 3, 5067089673161343,
        5, 3, 7811586662337152, 4609693912500871, 3, 5, 10731962564414083, 3, 15763264418581128,
        1372668327365269, 3, 11, 7846701243599511, 3, 7, 5, 3, 10344529672047270, 14989001000946340, 3, 5, 7, 3,
        15059399812876973, 13, 3, 4715179384343223, 13792719466891959, 3, 5066915731376831, 5, 3,
        5981771678223044, 11, 3, 5, 8867019043834568, 3, 17, 3659472126610132, 3, 9464934329256662, 7, 3, 11, 5,
        3, 19316844133288659, 12807666564958943, 3, 5, 1935727802813158, 3, 17803892508035811,
        11576065370622703, 3, 7, 7635263221762808, 3, 11365062215600887, 5, 3, 12385348877093630, 7, 3, 5, 11,
        3, 19, 9429734919932687, 3, 19492762769033989, 17, 3, 13159485598665491, 5, 3, 7, 10485386340436767, 3,
        5] (by decide +kernel) (by decide +kernel))
      (cube_block 1358 1509 [
        4750189808159528, 3, 11893074757913373, 7, 3, 9957560632838960, 19, 3, 13, 5, 3, 4609776588163895,
        9113077720222527, 3, 5, 6896410736724806, 3, 7, 11, 3, 14989116975254341, 13, 3, 4293330916576068, 5, 3,
        10239108618193753, 19668830660660040, 3, 5, 4152734087351111, 3, 9676009420852071, 15165105401957215, 3,
        13828012287953767, 12561223494339437, 3, 7, 5, 3, 7811171126971258, 17, 3, 5, 7, 3, 13,
        4433541195369352, 3, 6403844559670156, 11, 3, 11576035302017936, 5, 3, 7142997693041555,
        4750393818680215, 3, 5, 13, 3, 11, 19, 3, 15622383053310883, 7, 3, 5700447026645931, 5, 3,
        15833455997291440, 6333480110590904, 3, 5, 8268695737469885, 3, 2533595840646082, 8480116575079355, 3,
        7, 12561408179309507, 3, 16009396118358982, 5, 3, 13, 7, 3, 5, 11048293342972890, 3, 14004171444915152,
        17, 3, 11, 11435376198519781, 3, 7318989348998117, 5, 3, 7, 10309614805421038, 3, 5, 17557798390205416,
        3, 10520452602465277, 7, 3, 17, 6615249289579521, 3, 14743048622115834, 5, 3, 880082823121934, 11, 3, 5,
        19, 3, 7, 12807625774205976, 3, 13, 3307655249169444, 3, 11, 5, 3, 13194831024426020, 2393137524214827,
        3, 5, 15481649856744496, 3, 4222445702679610, 13, 3, 13581692690402363, 4152231574899776, 3, 7, 5, 3,
        9852059053329482, 13757925934369853, 3, 5, 7] (by decide +kernel) (by decide +kernel)))
      (glue_blocks 1509 1660 1811
      (cube_block 1509 1660 [
        3, 12174168558177366, 17417099568188485, 3, 14039131411909718, 13264989324741723, 3, 19, 5, 3, 11,
        7178323801508963, 3, 5, 7177912554720370, 3, 11998271388683380, 4187469636177013, 3, 14637151913938040,
        7, 3, 9254113706216572, 5, 3, 7811617803766912, 13, 3, 5, 13546632869678216, 3, 12174356459326607, 11,
        3, 7, 16255709260942486, 3, 17487171956968600, 5, 3, 15376060236205217, 7, 3, 5, 17, 3,
        16431673006558378, 10591072604654767, 3, 10414933843217591, 11716870504680631, 3, 13, 5, 3, 7,
        13440873597471939, 3, 5, 11013272186784967, 3, 17, 7, 3, 19, 11, 3, 9711578191400148, 5, 3,
        2076464217263326, 14144550299536609, 3, 5, 7319053773933794, 3, 7, 19457563363118310, 3,
        9289314184105198, 12244609245744371, 3, 11822598641257715, 5, 3, 9816815626456319, 12772327575096576, 3,
        5, 10450104261577991, 3, 13, 25474319703969011, 3, 10133476046114065, 17, 3, 7, 5, 3, 13476056903126298,
        6474234780716320, 3, 5, 7, 3, 10907854355696930, 14637305465474340, 3, 11, 13792835429829933, 3, 17, 5,
        3, 16502168441916722, 12807963994033455, 3, 5, 8620462145834308, 3, 19, 11611275511860552, 3,
        26107650209189172, 7, 3, 5981673970634068, 5, 3, 13, 11, 3, 5, 23, 3, 3061390411828582,
        18894586564480352, 3, 7, 19, 3, 11, 5, 3, 12420753372810608, 7, 3, 5, 5102238614293886, 3] (by decide +kernel) (by decide +kernel))
      (cube_block 1660 1811 [
        26072430401686893, 5735488592514437, 3, 12068657318825352, 16502114760330628, 3, 23, 5, 3, 7,
        10907643909148053, 3, 5, 11, 3, 7319082762898842, 7, 3, 13, 10520856335027617, 3, 15446672715189668, 5,
        3, 11, 10379780609117621, 3, 5, 15200295145606580, 3, 7, 13, 3, 22272612697738672, 10696917774699962, 3,
        13124462287326660, 5, 3, 15939159443213770, 16502046041116110, 3, 5, 2674530896907736, 3,
        10555636979437021, 11, 3, 23820661719698896, 9957937513991645, 3, 7, 5, 3, 19950292746604003,
        17980004415016421, 3, 5, 7, 3, 17381643531324918, 15129933911133687, 3, 17, 7635570313661953, 3,
        15094876236877309, 5, 3, 18014999807200775, 13, 3, 5, 14144753236938256, 3, 23, 7776072651247132, 3,
        12526323664358937, 7, 3, 10380111330217502, 5, 3, 19, 5419178208759333, 3, 5, 8374159736737332, 3, 11,
        8092915608391224, 3, 7, 6403891806211648, 3, 13, 5, 3, 10168927781293637, 7, 3, 5, 19, 3,
        20442744034889293, 19457840397094468, 3, 7143049231830616, 13, 3, 16185567076257368, 5, 3, 7,
        7529974245363304, 3, 5, 5594894987071085, 3, 12455849691352688, 7, 3, 11, 16255831672655477, 3,
        17944683681746552, 5, 3, 6404180643122818, 9993015583215235, 3, 5, 2181802584411790, 3, 7,
        9746567143100050, 3, 9605840387837590, 15622448545369749, 3, 19, 5, 3, 23, 11, 3, 5, 13, 3,
        8620451415428784] (by decide +kernel) (by decide +kernel))))
      (glue_blocks 1811 2113 2415
      (glue_blocks 1811 1962 2113
      (cube_block 1811 1962 [
        11435304260341425, 3, 20196450202259118, 6896473015979704, 3, 7, 5, 3, 12068824823205566, 19, 3, 5, 7,
        3, 17, 1478427601833675, 3, 13053926036770513, 12807779315584720, 3, 4961465692262105, 5, 3, 13,
        11435400897728224, 3, 5, 11, 3, 13265105288859367, 9324437350518507, 3, 11646634903277294, 7, 3,
        14355847656279795, 5, 3, 11, 23, 3, 5, 1408331588210423, 3, 20970653504900860, 12702102713929481, 3, 7,
        17, 3, 1970804799672085, 5, 3, 2956249612947221, 7, 3, 5, 11435410561109794, 3, 23328228689350417, 11,
        3, 13, 7318883049475886, 3, 17, 5, 3, 7, 12631844564471607, 3, 5, 12068676649520960, 3,
        10943249183346489, 7, 3, 9359352218160972, 16361279567433545, 3, 20372382808084298, 5, 3,
        8198270088712024, 15305766651891542, 3, 5, 14390852714303326, 3, 7, 13546698375139167, 3,
        3483809036767080, 11, 3, 7811283867012976, 5, 3, 14883743163092846, 17, 3, 5, 4468899515600765, 3, 11,
        12807860923043708, 3, 11787336956907397, 23, 3, 7, 5, 3, 8621026938556298, 13, 3, 5, 7, 3,
        5982005754728348, 8233488817688482, 3, 16783489877381026, 19, 3, 13969128805732254, 5, 3,
        15904045933367211, 12597132640554908, 3, 5, 12596790115438514, 3, 14039260260503479, 21181853149958065,
        3, 11, 7, 3, 13, 5, 3, 9711420351254478, 22941165159288767, 3, 5, 12701985684328406, 3,
        6404116214616026, 17] (by decide +kernel) (by decide +kernel))
      (cube_block 1962 2113 [
        3, 7, 13, 3, 16466996960169953, 5, 3, 7987514967429098, 7, 3, 5, 6157643076079606, 3, 19563209892106226,
        4398437354442748, 3, 17, 11857683159814143, 3, 11, 5, 3, 7, 16290935512698890, 3, 5, 23, 3, 13, 7, 3,
        12666842112823324, 11189206932099101, 3, 13230119549931548, 5, 3, 19914973088583715, 19774391299772447,
        3, 5, 11, 3, 7, 18542873844289584, 3, 9465414288216116, 6685410804338750, 3, 23, 5, 3, 11,
        23961387399286844, 3, 5, 5629890376798288, 3, 9746530635780179, 10098460254867540, 3, 3694757429874778,
        7846468242804828, 3, 7, 5, 3, 13, 10168593850536040, 3, 5, 7, 3, 5172940216668266, 11, 3,
        17029805179441268, 20161396830015601, 3, 9254151292457082, 5, 3, 18015004115800189, 6263393761071236, 3,
        5, 19, 3, 17452007981518988, 9641139652300943, 3, 6720902267146386, 7, 3, 15024400121073815, 5, 3,
        2920707686109346, 9113232337866915, 3, 5, 17, 3, 10661324309237933, 16009489534881963, 3, 7, 11, 3,
        15728168095748275, 5, 3, 4926591631134906, 7, 3, 5, 8761479882019014, 3, 11, 13, 3, 5348422919065810,
        12702347527196877, 3, 19, 5, 3, 7, 29, 3, 5, 17029981270970591, 3, 8233518881149162, 7, 3,
        15306379755163864, 15270579056709871, 3, 20161720034332897, 5, 3, 11893153138643188, 19, 3, 5,
        11716934930338050, 3, 7, 17733617182707971, 3] (by decide +kernel) (by decide +kernel)))
      (glue_blocks 2113 2264 2415
      (cube_block 2113 2264 [
        11, 17, 3, 14531789919162640, 5, 3, 29, 13, 3, 5, 10274152336429346, 3, 12631951937966368, 23, 3,
        23715067818545437, 29415088564277527, 3, 7, 5, 3, 5665200379531575, 11, 3, 5, 7, 3, 13546675827380543,
        9324963488108852, 3, 19, 10027875690254668, 3, 11, 5, 3, 23, 16079874379682132, 3, 5, 12455756283122012,
        3, 5348823422570844, 6897118329868632, 3, 19668672810914147, 7, 3, 20618779712033126, 5, 3,
        21991197860991332, 17, 3, 5, 11, 3, 14777944160080254, 17487222426112381, 3, 7, 21005812094767488, 3,
        16466967968977287, 5, 3, 11, 7, 3, 5, 7987243309470106, 3, 13, 16079895848948124, 3, 6052313299325346,
        6650253274223014, 3, 15059567311196582, 5, 3, 7, 23, 3, 5, 13, 3, 19, 7, 3, 16994612224594366,
        10978095328039362, 3, 29, 5, 3, 8233655248523725, 17030071477375430, 3, 5, 10099135636246975, 3, 7, 17,
        3, 23, 19, 3, 17311395041808865, 5, 3, 13, 16467078572118502, 3, 5, 16677924960637424, 3,
        9113631770644976, 13792818246455800, 3, 17, 11, 3, 7, 5, 3, 31, 9500160569020940, 3, 5, 7, 3, 11,
        6333600370332184, 3, 8620560934146588, 10661323240051229, 3, 13406112276779546, 5, 3, 13617173418414625,
        17276599375630873, 3, 5, 11224247424717359, 3, 4504424263619118, 6544909537088052, 3, 13] (by decide +kernel) (by decide +kernel))
      (cube_block 2264 2415 [
        7, 3, 16572914073637424, 5, 3, 13898568934822465, 31, 3, 5, 15235351736848972, 3, 25720860485718589, 13,
        3, 7, 5278081018073690, 3, 1654496564810328, 5, 3, 17, 7, 3, 5, 28254133131317845, 3, 15376095663985262,
        10696709472424559, 3, 29, 17382321062187616, 3, 20689086180364918, 5, 3, 7, 11, 3, 5, 9992713867465354,
        3, 12209743767114377, 7, 3, 11400690046767754, 9007590101455510, 3, 11, 5, 3, 19, 13, 3, 5, 17, 3, 7,
        7037816093708965, 3, 18894812055769770, 9746459764658868, 3, 15622533377200820, 5, 3, 11224413847491260,
        20935561470710454, 3, 5, 11, 3, 17, 12315119716078282, 3, 22131686236820169, 20935382154285772, 3, 7, 5,
        3, 11, 11119231171629780, 3, 5, 7, 3, 18261766092952279, 29, 3, 10098814594192102, 13, 3, 23, 5, 3,
        6439170664665850, 19563236738896630, 3, 5, 31, 3, 16009408997364484, 11, 3, 10661386582594315, 7, 3, 19,
        5, 3, 10907767380939542, 19880004544533264, 3, 5, 16150334396568347, 3, 13, 21955724648092448, 3, 7,
        14918983369528102, 3, 17, 5, 3, 6439296290624309, 7, 3, 5, 13, 3, 8972632291709760, 24629967775929144,
        3, 13511701904757568, 11, 3, 20478000356397895, 5, 3, 7, 15587586305823565, 3, 5, 16502217837679447, 3,
        11, 7, 3, 22483580427637598, 7635648695178086] (by decide +kernel) (by decide +kernel))))))
      (glue_blocks 2415 3623 4831
      (glue_blocks 2415 3019 3623
      (glue_blocks 2415 2717 3019
      (glue_blocks 2415 2566 2717
      (cube_block 2415 2566 [
        3, 18648615934661475, 5, 3, 13, 17, 3, 5, 15728117628965750, 3, 7, 11400259469677439, 3, 19,
        6017346893648769, 3, 6122644459656073, 5, 3, 7776928426824575, 13968924792820622, 3, 5, 29, 3,
        16256361025147786, 9605963872048028, 3, 11, 11083832050684832, 3, 7, 5, 3, 18648441984226217,
        14039267775189932, 3, 5, 7, 3, 11083599052772281, 31, 3, 13, 13933476284502977, 3, 13616835187676101, 5,
        3, 24911399812830145, 11, 3, 5, 14320858715231182, 3, 14637352705168341, 13, 3, 14637427864245210, 7, 3,
        11, 5, 3, 12174388678562792, 18331741845197799, 3, 5, 30470812988871643, 3, 19, 13722853239395311, 3, 7,
        19492919526527992, 3, 17909525086278653, 5, 3, 23, 7, 3, 5, 11, 3, 25368785914434569, 5348685985322004,
        3, 19844839493276690, 19, 3, 18894969886348310, 5, 3, 7, 13, 3, 5, 15517095146361897, 3,
        15024463469679662, 7, 3, 31, 9852540088325171, 3, 16115112444662842, 5, 3, 9852399432143936, 29, 3, 5,
        6861610766734410, 3, 7, 11, 3, 14039136777901140, 15798602343552082, 3, 13, 5, 3, 17, 23, 3, 5,
        11013072469857386, 3, 22378545934931029, 11717107796546669, 3, 13124582544807023, 13, 3, 7, 5, 3, 29,
        12807623621907585, 3, 5, 7, 3, 13969136324449412, 19, 3, 23, 11, 3] (by decide +kernel) (by decide +kernel))
      (cube_block 2566 2717 [
        10837435146081430, 5, 3, 21181726448653464, 11329741481350304, 3, 5, 17, 3, 11, 18402682895438999, 3,
        14250362190402733, 7, 3, 16431764266751155, 5, 3, 11998512980890810, 9852507881936056, 3, 5, 13, 3, 17,
        20091056008926404, 3, 7, 5172563337057488, 3, 16431874870449359, 5, 3, 19, 7, 3, 5, 15974581113591003,
        3, 11541091457111268, 10344850721084646, 3, 11, 23, 3, 31, 5, 3, 7, 5947272357647598, 3, 5, 19, 3,
        6087705974150400, 7, 3, 8339271716869385, 17, 3, 8303962785092880, 5, 3, 10345141704070415, 11, 3, 5,
        10098331407160606, 3, 7, 8479877133735204, 3, 6404147356472615, 24383653565043999, 3, 11, 5, 3,
        16256071121573165, 6157727903028534, 3, 5, 29555841070175534, 3, 24242867740939576, 18437439911728444,
        3, 13, 14637318342710598, 3, 7, 5, 3, 8233732555576657, 3237440049976660, 3, 5, 7, 3, 9993590037779790,
        13, 3, 14461402924291426, 19739145719944545, 3, 11682113480136036, 5, 3, 11, 17, 3, 5, 23, 3,
        9606426656871793, 7670638725043582, 3, 22307776672404858, 7, 3, 37, 5, 3, 25123065472619887,
        18191163265750410, 3, 5, 17733858772587918, 3, 25615128064365966, 11, 3, 7, 29, 3, 23, 5, 3, 31, 7, 3,
        5, 11752709854500264, 3, 34481750881670564, 6861647269893560, 3, 19, 19458112055580080, 3,
        11118827448669635] (by decide +kernel) (by decide +kernel)))
      (glue_blocks 2717 2868 3019
      (cube_block 2717 2868 [
        5, 3, 7, 10802030657508812, 3, 5, 37, 3, 10344616644777430, 7, 3, 29, 11, 3, 13, 5, 3, 4820869939336679,
        31, 3, 5, 18402012879164909, 3, 7, 12385695700850162, 3, 17, 13, 3, 18191132120880635, 5, 3,
        27620611499955707, 4223062029571586, 3, 5, 11822361342088718, 3, 8233609076250130, 21955963012158988, 3,
        5278637214340625, 16995462622680578, 3, 7, 5, 3, 11787442182919714, 19352539595445785, 3, 5, 7, 3, 13,
        19704412307559972, 3, 11, 13335985130083885, 3, 12209534394504763, 5, 3, 10978644008408631,
        15868880897021504, 3, 5, 13, 3, 5172591252117070, 29, 3, 18754017651201616, 7, 3, 14531620277753433, 5,
        3, 17, 11, 3, 5, 11435501828707943, 3, 11892738673514092, 18648729747822181, 3, 7, 8867442100770413, 3,
        11, 5, 3, 13, 7, 3, 5, 5137821343323777, 3, 29, 23, 3, 9465056731043472, 11083515297928850, 3,
        10099007867983500, 5, 3, 7, 14039367631312538, 3, 5, 11, 3, 16009382155196071, 7, 3, 22413571377206945,
        37, 3, 22413494086276775, 5, 3, 11, 28605896334907051, 3, 5, 11681901954209472, 3, 7, 19, 3, 13,
        17979906707166923, 3, 16854096996308686, 5, 3, 6158175649109715, 13230133517063894, 3, 5,
        19457825357829850, 3, 8832424152176345, 11, 3, 29204126204565211, 19880357796320990, 3, 7, 5] (by decide +kernel) (by decide +kernel))
      (cube_block 2868 3019 [
        3, 23328470289618661, 17382184702678765, 3, 5, 7, 3, 22976101509011197, 14391387442616061, 3,
        18226428172703489, 17, 3, 6228850410592001, 5, 3, 19, 23, 3, 5, 24207640424781590, 3, 31,
        15974675597629211, 3, 15094632503220005, 7, 3, 17, 5, 3, 13230160354875182, 13, 3, 5, 19, 3, 11,
        11540834832914240, 3, 7, 10661719442331458, 3, 12667323146409796, 5, 3, 9395087418234700, 7, 3, 5,
        18507851610494802, 3, 9078424852141912, 31, 3, 16220507714492257, 16291522855802712, 3, 13, 5, 3, 7, 17,
        3, 5, 26846639059474284, 3, 20689341738522482, 7, 3, 11, 13, 3, 19, 5, 3, 3273212830390148, 37, 3, 5,
        12491038361884563, 3, 7, 8374940347275154, 3, 14883508021172125, 23, 3, 17135664310982559, 5, 3,
        4328188870465450, 11, 3, 5, 17804314479269802, 3, 13, 14813374425307061, 3, 10204483673462709,
        3836206807160757, 3, 7, 5, 3, 15727958715406279, 11330383579256771, 3, 5, 7, 3, 6932468059936714, 17, 3,
        31, 41, 3, 16396579893483486, 5, 3, 29, 26952303841449948, 3, 5, 11, 3, 15657720966584304,
        23574283087058925, 3, 17, 7, 3, 30717175550941162, 5, 3, 11, 23891029390825472, 3, 5, 18191253454559238,
        3, 4961744863729678, 19141590137903106, 3, 7, 31, 3, 23292911172098070, 5, 3] (by decide +kernel) (by decide +kernel))))
      (glue_blocks 3019 3321 3623
      (glue_blocks 3019 3170 3321
      (cube_block 3019 3170 [
        37, 7, 3, 5, 23, 3, 41, 11, 3, 8902382731466802, 19950590177843245, 3, 18789075321198648, 5, 3, 7,
        11259457561827394, 3, 5, 5172621315774536, 3, 8797378297337918, 7, 3, 13, 12666809895786580, 3, 23, 5,
        3, 17, 23961382038149210, 3, 5, 8796584801704038, 3, 7, 13, 3, 11928532938299497, 11, 3,
        12069111512373362, 5, 3, 25966999686879348, 7248493899126910, 3, 5, 18402073010804865, 3, 11,
        19105762599147655, 3, 19809515528067211, 19, 3, 7, 5, 3, 11084309864454286, 31174403807680654, 3, 5, 7,
        3, 16853855399680165, 14496887945009315, 3, 18085416871401642, 7846626080004270, 3, 12209395882858674,
        5, 3, 18367210759854257, 13, 3, 5, 19950187528493245, 3, 17, 10485431435925702, 3, 11, 7, 3,
        18965008994048206, 5, 3, 33742940270565574, 22906029120919759, 3, 5, 22237535702816982, 3, 23,
        6017369442654433, 3, 7, 19985407331768551, 3, 13, 5, 3, 19070558891055346, 7, 3, 5, 4926338230294780, 3,
        37, 19, 3, 43, 13, 3, 11, 5, 3, 7, 15059595238185234, 3, 5, 27163695706478852, 3, 19845035979675926, 7,
        3, 41, 34341148685441300, 3, 17, 5, 3, 26917193574095137, 9922750991931696, 3, 5, 11, 3, 7, 23, 3, 29,
        13230378324597053, 3, 19703975301323077, 5, 3, 11] (by decide +kernel) (by decide +kernel))
      (cube_block 3170 3321 [
        8339214802393424, 3, 5, 13, 3, 18402496054892882, 43, 3, 22941179120064857, 11963832200042841, 3, 7, 5,
        3, 23, 17, 3, 5, 7, 3, 27128036741257582, 11, 3, 16432234563705205, 7635781838051710, 3,
        26600799436872046, 5, 3, 13, 31, 3, 5, 16326247662164368, 3, 18155985334901138, 26740973205920145, 3,
        15024666415667607, 7, 3, 29626146478070169, 5, 3, 27515396599880090, 5736089885874596, 3, 5,
        6791109952215472, 3, 21639801892936097, 29, 3, 7, 11, 3, 19, 5, 3, 13757832518834628, 7, 3, 5,
        14039303202806220, 3, 11, 17, 3, 13, 31526437578578377, 3, 37, 5, 3, 7, 19, 3, 5, 17206157606951398, 3,
        29, 7, 3, 17, 17065357847894515, 3, 19035327282289146, 5, 3, 26741039766444539, 8339477869238786, 3, 5,
        11048660566219272, 3, 7, 24700575980755460, 3, 11, 20056005847915025, 3, 41, 5, 3, 15165763607304723,
        6298789661481504, 3, 5, 37, 3, 14708142351030821, 12878389652232746, 3, 19, 26424323512113710, 3, 7, 5,
        3, 20583887391169079, 11, 3, 5, 7, 3, 18719645035469363, 8339693693114951, 3, 16467654089448001, 23, 3,
        11, 5, 3, 17, 43, 3, 5, 29, 3, 10063827787127393, 11225401695705683, 3, 10837431932197485, 7, 3, 13, 5,
        3, 25861668838218351, 32265207387134574] (by decide +kernel) (by decide +kernel)))
      (glue_blocks 3321 3472 3623
      (cube_block 3321 3472 [
        3, 5, 11, 3, 20337416401984130, 17241084294634117, 3, 7, 13, 3, 32441423455394427, 5, 3, 11, 7, 3, 5,
        17, 3, 19, 3695059152181925, 3, 16642807146257065, 19739212279814825, 3, 32371142764829332, 5, 3, 7,
        12701948104055480, 3, 5, 41, 3, 13, 7, 3, 6404106549992136, 19, 3, 14743430881581765, 5, 3,
        16080133157722832, 19106106193025744, 3, 5, 13, 3, 7, 4891331023805153, 3, 29063199746661086,
        25685668597308127, 3, 18226578484501221, 5, 3, 30576166399810281, 20618955809463023, 3, 5,
        15235755459975926, 3, 17171003302877944, 31, 3, 15059835748293376, 11, 3, 7, 5, 3, 13, 29, 3, 5, 7, 3,
        11, 11682000733870876, 3, 31104070486629143, 16502168454437666, 3, 17, 5, 3, 22413356630022953,
        23117177228466984, 3, 5, 14285309265582902, 3, 26424278416497461, 19, 3, 14531795288005439, 7, 3,
        24629929124731713, 5, 3, 29, 36346658983091003, 3, 5, 17487310472518482, 3, 12315542770916179, 47, 3, 7,
        43, 3, 22624404893866847, 5, 3, 17980121453140838, 7, 3, 5, 13723017518783339, 3, 17664167559240543, 13,
        3, 31, 28816931691731830, 3, 23856005016984443, 5, 3, 7, 11, 3, 5, 12068732481543056, 3, 23, 7, 3, 37,
        24418976435018645, 3, 11, 5, 3, 25192828627295136, 7389276487064488, 3] (by decide +kernel) (by decide +kernel))
      (cube_block 3472 3623 [
        5, 19, 3, 7, 41, 3, 47, 31, 3, 11787723507342266, 5, 3, 19211746281626557, 13, 3, 5, 11, 3,
        20970923014888393, 17, 3, 23328200780028880, 30224643716848586, 3, 7, 5, 3, 11, 37, 3, 5, 7, 3,
        15060016147045351, 23, 3, 17, 9958211320486897, 3, 13, 5, 3, 10661560534277119, 16995609731308526, 3, 5,
        12807912452037638, 3, 43, 11, 3, 29907633254636555, 7, 3, 22659853391174672, 5, 3, 23, 19, 3, 5,
        13828126105443365, 3, 35291087006538780, 20900191337880618, 3, 7, 28817437415906336, 3, 31, 5, 3,
        17557993819577399, 7, 3, 5, 22413928945884210, 3, 13, 6896707087899722, 3, 13898492703120461, 11, 3,
        19528004052556882, 5, 3, 7, 14778188982852698, 3, 5, 13, 3, 11, 7, 3, 19, 29, 3, 7987684614380656, 5, 3,
        37, 23, 3, 5, 12561713123957885, 3, 7, 28394829805919358, 3, 25615188181064836, 1794986018970764, 3,
        25052821264833660, 5, 3, 13, 26846539193359507, 3, 5, 17, 3, 20829847284161696, 21569053036518558, 3,
        11, 41, 3, 7, 5, 3, 16959946463321262, 7952226444876982, 3, 5, 7, 3, 17, 37, 3, 15904100699053252,
        19669439478799546, 3, 21181770472594633, 5, 3, 47, 11, 3, 5] (by decide +kernel) (by decide +kernel)))))
      (glue_blocks 3623 4227 4831
      (glue_blocks 3623 3925 4227
      (glue_blocks 3623 3774 3925
      (cube_block 3623 3774 [
        19986158950522059, 3, 19, 12139076533296352, 3, 13, 7, 3, 11, 5, 3, 31, 40076266828602592, 3, 5,
        15517091931626742, 3, 41, 13, 3, 7, 17, 3, 27339300805418240, 5, 3, 43, 7, 3, 5, 11, 3,
        20372923968658706, 29, 3, 14109421766745376, 12103905045749026, 3, 17, 5, 3, 7, 31, 3, 5,
        27973221881126170, 3, 12631871416507703, 7, 3, 17417529066593588, 6826998694976824, 3,
        11260516270349620, 5, 3, 12948908713286981, 13, 3, 5, 28817063746739530, 3, 7, 11, 3, 18226223088803162,
        15340857607593310, 3, 25052167368252765, 5, 3, 493176062516584, 17, 3, 5, 17487831232814440, 3,
        8621021566803314, 19, 3, 19211529379683703, 17804062157839738, 3, 7, 5, 3, 18226268180651396,
        19809817250602371, 3, 5, 7, 3, 21040953524755856, 32230192652656006, 3, 24841531424480651, 11, 3,
        12561539169459613, 5, 3, 7459673148399012, 23891223736884640, 3, 5, 24207850885520806, 3, 11,
        9254341341453744, 3, 12068963331186101, 7, 3, 23, 5, 3, 19, 25475341897145765, 3, 5, 29, 3, 13, 17, 3,
        7, 14673344533536200, 3, 25404196838383059, 5, 3, 17839123046047199, 7, 3, 5, 13, 3, 47,
        25122568322653673, 3, 11, 31455912061869547, 3, 24981921035886065, 5, 3, 7, 18296656248577534, 3, 5,
        25122548998249985] (by decide +kernel) (by decide +kernel))
      (cube_block 3774 3925 [
        3, 16713525944589830, 7, 3, 43, 23152222004256270, 3, 7108109672455700, 5, 3, 13, 11, 3, 5,
        17768903549099554, 3, 7, 34728164960181790, 3, 15517131652963884, 20760220506824226, 3, 11, 5, 3,
        36593253452357156, 39407838941060648, 3, 5, 7144197065023018, 3, 23, 20021000796905026, 3,
        9922565239610956, 6333787199053390, 3, 7, 5, 3, 17, 19, 3, 5, 7, 3, 31, 43, 3, 13, 29168792583708262, 3,
        13405969472462447, 5, 3, 11, 29, 3, 5, 37, 3, 15939595375484541, 13, 3, 19950368991420037, 7, 3,
        13300419577421453, 5, 3, 16115137130634899, 41, 3, 5, 17, 3, 30822507457257113, 11, 3, 7, 47, 3,
        17804095442034346, 5, 3, 29, 7, 3, 5, 5946765549674170, 3, 17, 16502592582426298, 3, 6404779787034301,
        1232066129731270, 3, 16151009770380991, 5, 3, 7, 13, 3, 5, 53, 3, 30928308611751633, 7, 3,
        24032111556828890, 11, 3, 41, 5, 3, 26670851410173671, 9605924141997808, 3, 5, 20020542318288628, 3, 7,
        26670910470889204, 3, 26565185570479865, 17, 3, 13, 5, 3, 41237424150486773, 30717044535631622, 3, 5,
        18472927078194958, 3, 19, 11928671443197716, 3, 31, 13, 3, 7, 5, 3, 22554437724938017, 23, 3, 5, 7, 3] (by decide +kernel) (by decide +kernel)))
      (glue_blocks 3925 4076 4227
      (cube_block 3925 4076 [
        22554036134944563, 19950725461188401, 3, 11, 19, 3, 53, 5, 3, 10626265564847944, 2675072063446854, 3, 5,
        15516808460771152, 3, 13, 18402622759411535, 3, 23, 7, 3, 29, 5, 3, 29063237333917535, 11, 3, 5, 13, 3,
        12209544056282994, 6861559227654004, 3, 7, 29028244070309746, 3, 11, 5, 3, 19704379029200766, 7, 3, 5,
        41, 3, 16362002191032200, 13652032450305938, 3, 22238146664832900, 30646536212815762, 3,
        7882361283420056, 5, 3, 7, 20161277644316579, 3, 5, 11, 3, 20126078244855725, 7, 3, 21710418663448481,
        23, 3, 22307634940059576, 5, 3, 11, 47, 3, 5, 10450646500024262, 3, 7, 17, 3, 11576544255057872, 29, 3,
        31, 5, 3, 41, 17417363700293595, 3, 5, 19669567250178008, 3, 13053932483452906, 11, 3, 13,
        5278559907717104, 3, 7, 5, 3, 19, 809869771481086, 3, 5, 7, 3, 8691795110404097, 13, 3, 29,
        29450450101575688, 3, 43, 5, 3, 25474364808470549, 5700775592730650, 3, 5, 19, 3, 50209641939836938,
        37578144220127257, 3, 6509900186460203, 7, 3, 14110060637757485, 5, 3, 16115302488154166, 37, 3, 5, 23,
        3, 11, 28535450276700224, 3, 7, 25615035705827401, 3, 34094841966895174, 5, 3, 17, 7, 3, 5,
        30541104425410647, 3, 35854105698705490] (by decide +kernel) (by decide +kernel))
      (cube_block 4076 4227 [
        7741469176897634, 3, 15059452421251176, 43, 3, 19, 5, 3, 7, 23997252520779880, 3, 5, 14039957117247602,
        3, 53, 7, 3, 11, 15095221989286019, 3, 13, 5, 3, 31, 19, 3, 5, 17, 3, 7, 22800729398091928, 3,
        13969067607859362, 13, 3, 26283647221506214, 5, 3, 12631723240890544, 11, 3, 5, 12807693413163192, 3,
        17, 29907995109630132, 3, 22906282516619450, 31455959305822396, 3, 7, 5, 3, 37, 31, 3, 5, 7, 3, 13, 47,
        3, 19, 28078314350551258, 3, 25615254751191265, 5, 3, 52707808596926669, 24383995019206885, 3, 5, 11, 3,
        23, 31561449068798195, 3, 30294900799348982, 7, 3, 18120663519338755, 5, 3, 11, 24806216065065220, 3, 5,
        10696962872058128, 3, 43, 37, 3, 7, 12315745714938136, 3, 17, 5, 3, 13, 7, 3, 5, 29, 3,
        13019116402516274, 11, 3, 47, 15939204544078139, 3, 19246971451023675, 5, 3, 7, 13722972425855300, 3, 5,
        43489411856605496, 3, 19, 7, 3, 21991619833373006, 14883753900745049, 3, 20126387485712731, 5, 3,
        23433945029615965, 17, 3, 5, 43, 3, 7, 16749533862633822, 3, 13, 11, 3, 10838415472959853, 5, 3, 23,
        17663694033691007, 3, 5, 31, 3, 11, 13] (by decide +kernel) (by decide +kernel))))
      (glue_blocks 4227 4529 4831
      (glue_blocks 4227 4378 4529
      (cube_block 4227 4378 [
        3, 13054188025258387, 3906401607819668, 3, 7, 5, 3, 6967142408462752, 25897050783719832, 3, 5, 7, 3, 37,
        16502850272698789, 3, 10943632511639979, 11822561056694708, 3, 31561862458810794, 5, 3, 53,
        25333985943888312, 3, 5, 11084564341137851, 3, 41, 17, 3, 11, 7, 3, 29661652981555660, 5, 3,
        34270821808251346, 13, 3, 5, 25510316897640915, 3, 19492841149145575, 19, 3, 7, 24701014061818337, 3,
        28042950661120495, 5, 3, 14355980811018745, 7, 3, 5, 24594853206499838, 3, 31, 18402641009287682, 3, 23,
        20513764551434758, 3, 11, 5, 3, 7, 14180384295887382, 3, 5, 7530100950049312, 3, 17100689316684320, 7,
        3, 28148674498077219, 13, 3, 26529843357196844, 5, 3, 19, 16255725368549944, 3, 5, 11, 3, 7, 31, 3,
        25369478479487546, 25157959928652356, 3, 32018954356073030, 5, 3, 11, 59, 3, 5, 19, 3, 13,
        19000423151837792, 3, 25052499147367007, 23, 3, 7, 5, 3, 33250335454700137, 16502707463201390, 3, 5, 7,
        3, 20865246418707067, 11, 3, 4434495755166334, 14708160613819010, 3, 37, 5, 3, 32300560326861446, 53, 3,
        5, 17, 3, 14532395509031574, 9746712096318110, 3, 16150399886795425, 7, 3, 19, 5, 3, 13,
        11013339828527792, 3, 5, 29802254084022960, 3, 17, 29133550233461432, 3] (by decide +kernel) (by decide +kernel))
      (cube_block 4378 4529 [
        7, 11, 3, 29, 5, 3, 59, 7, 3, 5, 37, 3, 11, 14708097251975895, 3, 7776950977077977, 29591165053510360,
        3, 16150173330612964, 5, 3, 7, 30435593203786468, 3, 5, 23, 3, 34305855887418091, 7, 3, 13, 17, 3,
        22729929005048576, 5, 3, 19704331780039428, 36346620314690305, 3, 5, 47, 3, 7, 13, 3, 11,
        19387755110310679, 3, 17, 5, 3, 28395351653491480, 7108581045248801, 3, 5, 15763688557912874, 3,
        19598412521317169, 21850438898754353, 3, 33215146774176561, 29, 3, 7, 5, 3, 20795069876642623, 11, 3, 5,
        7, 3, 48028200149230394, 35361609310282565, 3, 21603888439403349, 21111605728682837, 3, 11, 5, 3,
        30611408765461339, 13, 3, 5, 19000457502860136, 3, 47, 43, 3, 29, 7, 3, 31, 5, 3, 61, 23363241264915328,
        3, 5, 11, 3, 19, 9324918394594187, 3, 7, 17205700195885972, 3, 13, 5, 3, 11, 7, 3, 5, 18085999924454304,
        3, 23, 7390068906206117, 3, 18613720396506027, 13, 3, 41, 5, 3, 7, 12948423392502718, 3, 5,
        2076555485750212, 3, 33004522641793977, 7, 3, 10626830353441738, 53, 3, 23398669370762192, 5, 3,
        15481642348848090, 32018857712952278, 3, 5, 26847099691475928, 3, 7, 29, 3, 17] (by decide +kernel) (by decide +kernel)))
      (glue_blocks 4529 4680 4831
      (cube_block 4529 4680 [
        7002360065303534, 3, 24630103072842734, 5, 3, 12983982497735670, 61, 3, 5, 13, 3, 11154284548531203, 23,
        3, 6404634832249863, 11, 3, 7, 5, 3, 17980337275347986, 30189120042574868, 3, 5, 7, 3, 11, 19, 3,
        28816944572376100, 47, 3, 59, 5, 3, 13, 13652338466858037, 3, 5, 17030354941682744, 3,
        14954816281027639, 33813576376722487, 3, 37, 7, 3, 18860486672589886, 5, 3, 17, 19880955879924802, 3, 5,
        41, 3, 19352795146888278, 17241384933172317, 3, 7, 12068872068637798, 3, 17628286329070696, 5, 3, 19, 7,
        3, 5, 25087262606632054, 3, 23820789493081209, 20232268093465720, 3, 13, 15868937802327171, 3, 47, 5, 3,
        7, 11, 3, 5, 17, 3, 30400642892080273, 7, 3, 15517257286952094, 25580178824733853, 3, 11, 5, 3, 41,
        24419239511827623, 3, 5, 29239638061458602, 3, 7, 3624678596650170, 3, 23, 12808631869023414, 3,
        45952516554925226, 5, 3, 22096544826336456, 6967189647336652, 3, 5, 11, 3, 23961722408608977,
        27585880237548752, 3, 11892951283049692, 8762394713826517, 3, 7, 5, 3, 11, 13, 3, 5, 7, 3,
        19739130688480499, 24735613250872562, 3, 21991118395450616, 17, 3, 15516915833251072, 5, 3,
        4961868345943301, 19, 3, 5, 53, 3, 44333712226821379, 11, 3, 17698886995584276, 7] (by decide +kernel) (by decide +kernel))
      (cube_block 4680 4831 [
        3, 13, 5, 3, 37, 31421185123493143, 3, 5, 31, 3, 17381640311973168, 17733863065462064, 3, 7, 13, 3,
        33250774591612207, 5, 3, 31280633375401265, 7, 3, 5, 13300340117611850, 3, 37859744800351555, 41, 3, 19,
        11, 3, 20231773092193625, 5, 3, 7, 17, 3, 5, 61, 3, 11, 7, 3, 23222556389221744, 43, 3, 53, 5, 3, 29,
        31526495546189176, 3, 5, 13, 3, 7, 12561997666133384, 3, 59, 17628392634951055, 3, 36874612450960779, 5,
        3, 18472743463986586, 24384106686490006, 3, 5, 23, 3, 31, 12807766427936170, 3, 11, 10451026603156907,
        3, 7, 5, 3, 13, 19986574481728938, 3, 5, 7, 3, 19, 17, 3, 16221168064144840, 32934354712503738, 3, 23,
        5, 3, 32089339214833105, 11, 3, 5, 28360486175778252, 3, 13687367140845028, 31, 3, 17, 7, 3, 11, 5, 3,
        23609523289073140, 19668847834015223, 3, 5, 45670812860261869, 3, 37, 9289684625401346, 3, 7,
        23680082079131143, 3, 25123410127627774, 5, 3, 14638096801605133, 7, 3, 5, 11, 3, 43, 13, 3,
        10098593401415206, 31491072825206306, 3, 29, 5, 3, 7, 3202485456971316, 3, 5, 26389565426968115, 3,
        32230007991182903, 7, 3, 13406352795117121, 41, 3] (by decide +kernel) (by decide +kernel)))))))
      (glue_blocks 4831 7246 9662
      (glue_blocks 4831 6038 7246
      (glue_blocks 4831 5434 6038
      (glue_blocks 4831 5132 5434
      (glue_blocks 4831 4981 5132
      (cube_block 4831 4981 [
        13899167012234820, 5, 3, 17, 24489708116616778, 3, 5, 35818848285042257, 3, 7, 11, 3, 31,
        26636412219106898, 3, 23680205551969892, 5, 3, 23820769109714539, 13, 3, 5, 43, 3, 16748314103129722,
        59, 3, 29943757157705325, 20619768627570292, 3, 7, 5, 3, 11998549488510604, 14285962101827211, 3, 5, 7,
        3, 41, 17945003649607320, 3, 28430077545195161, 11, 3, 13, 5, 3, 19, 13935119102617235, 3, 5,
        24947472160106147, 3, 11, 23, 3, 47, 7, 3, 15271013924579008, 5, 3, 28184065029383872,
        18086428337120958, 3, 5, 19, 3, 18542957597501139, 61, 3, 7, 14180503477397208, 3, 37, 5, 3, 23, 7, 3,
        5, 33778225568229095, 3, 13, 36769110875776745, 3, 11, 17, 3, 67, 5, 3, 7, 26107868183996162, 3, 5, 13,
        3, 38422805356521220, 7, 3, 18965339711579924, 14215089779418904, 3, 17, 5, 3, 43, 11, 3, 5, 37, 3, 7,
        8023265198516012, 3, 29485736488347437, 26530226682799920, 3, 11, 5, 3, 13, 19, 3, 5, 19212136045127488,
        3, 17382498228741957, 29, 3, 24559676354701135, 24383705106556753, 3, 7, 5, 3, 10767096473429854, 17, 3,
        5, 7, 3, 18965298916534120, 16255812343506796, 3, 23, 6369085392332658, 3] (by decide +kernel) (by decide +kernel))
      (cube_block 4981 5132 [
        34693016024098671, 5, 3, 11, 15200635524163452, 3, 5, 67, 3, 29, 53, 3, 13, 7, 3, 22413382397962130, 5,
        3, 37789393245185936, 39126791290529674, 3, 5, 31702187650164636, 3, 16010185310152609, 11, 3, 7,
        26952954534176672, 3, 37156254949517220, 5, 3, 12984061948667830, 7, 3, 5, 28676668787435448, 3,
        25016918573361090, 17, 3, 61, 23, 3, 12315561029576654, 5, 3, 7, 22272881135036372, 3, 5, 59, 3,
        7143670931204062, 7, 3, 17, 11, 3, 30154163303753705, 5, 3, 53, 13, 3, 5, 29, 3, 7, 33567208469899258,
        3, 26389088682878980, 37, 3, 10591539677833226, 5, 3, 24348353231530000, 31, 3, 5, 35466975578040340, 3,
        28712173150971919, 25122536104798238, 3, 43, 19, 3, 7, 5, 3, 13934044288428078, 41, 3, 5, 7, 3,
        18543696336922675, 51476460831123492, 3, 11, 13, 3, 15516964153108552, 5, 3, 17, 24454009421015118, 3,
        5, 23, 3, 16502976977414226, 30119288175765587, 3, 20126858864765017, 7, 3, 44122601712986200, 5, 3,
        6756564453271657, 11, 3, 5, 33496838654830700, 3, 13, 43, 3, 7, 18824232848894080, 3, 11, 5, 3,
        23961728847685766, 7, 3, 5, 13, 3, 23856120986314898, 19, 3, 37, 29063645343361175, 3, 25122538255755424] (by decide +kernel) (by decide +kernel)))
      (glue_blocks 5132 5283 5434
      (cube_block 5132 5283 [
        5, 3, 7, 29, 3, 5, 11, 3, 17, 7, 3, 12948547937052858, 11436555173570738, 3, 24806446918412472, 5, 3,
        11, 53, 3, 5, 31, 3, 7, 17944881252051155, 3, 28183736483752147, 10661580933736666, 3,
        20338210983684307, 5, 3, 19, 37, 3, 5, 38774420374956260, 3, 47, 11, 3, 18542978001119477, 17, 3, 7, 5,
        3, 35959658796493051, 24911950631938301, 3, 5, 7, 3, 23, 27057632551315726, 3, 13, 67, 3, 17, 5, 3,
        32898861104277781, 25685587000731935, 3, 5, 41, 3, 14778111668070700, 13, 3, 53, 7, 3, 61, 5, 3,
        27831695169562940, 59, 3, 5, 27268760252328260, 3, 11, 25228255667562824, 3, 7, 71, 3, 19, 5, 3,
        32793073891060054, 7, 3, 5, 21041246653032802, 3, 27303936038840678, 23, 3, 24243221006231914,
        20092096459024738, 3, 12315944359962990, 5, 3, 7, 13, 3, 5, 33321539569199470, 3, 32511618257725823, 7,
        3, 11, 30928156157258121, 3, 29, 5, 3, 23, 21885645819062680, 3, 5, 11893383996909982, 3, 7,
        27022742384257442, 3, 27374320884656552, 47, 3, 13, 5, 3, 59, 11, 3, 5, 31491470114007476, 3,
        15798686086998465, 17, 3, 19, 13, 3, 7, 5] (by decide +kernel) (by decide +kernel))
      (cube_block 5283 5434 [
        3, 25616067580340677, 34130113328556495, 3, 5, 7, 3, 71, 10133823945124322, 3, 17, 25545005203499492, 3,
        29556156765743590, 5, 3, 18015038460504562, 23, 3, 5, 11, 3, 13, 3378453488118272, 3, 31, 7, 3, 47, 5,
        3, 11, 11330092594637330, 3, 5, 13, 3, 38457826519951892, 41, 3, 7, 17241001602230820, 3, 43, 5, 3,
        31948384834923050, 7, 3, 5, 13758517574445616, 3, 19, 11, 3, 29, 31, 3, 26248747411679809, 5, 3, 7,
        10556040704830030, 3, 5, 10627546535602758, 3, 37, 7, 3, 14004304588483165, 19, 3, 37050566528346715, 5,
        3, 25756132908837478, 15833651418835564, 3, 5, 29310045473974890, 3, 7, 40287360187116144, 3, 73, 11, 3,
        21076278555814529, 5, 3, 11611773732891271, 18472604964924041, 3, 5, 17, 3, 11, 20444234382781057, 3,
        13, 20196670330481307, 3, 7, 5, 3, 61, 67, 3, 5, 7, 3, 17, 13, 3, 28184095101266609, 15764097652173491,
        3, 31, 5, 3, 38844783739480765, 47, 3, 5, 17839070441155276, 3, 18578603679689420, 19, 3, 11, 7, 3,
        19915391839677146, 5, 3, 36417032000973532, 21428385351871201, 3, 5, 31597214330170079, 3, 29,
        34763646759381735, 3, 7, 17, 3, 19563862729534197, 5, 3] (by decide +kernel) (by decide +kernel))))
      (glue_blocks 5434 5736 6038
      (glue_blocks 5434 5585 5736
      (cube_block 5434 5585 [
        17839644890934013, 7, 3, 5, 23, 3, 14989994211322630, 73, 3, 10521428637920014, 41, 3, 11, 5, 3, 7, 61,
        3, 5, 12456795657251615, 3, 43, 7, 3, 25439515428891436, 4363628793932594, 3, 13, 5, 3,
        22061445265468219, 2253020659821371, 3, 5, 11, 3, 7, 28078033018923848, 3, 38141858652072762, 13, 3,
        28500231529900882, 5, 3, 11, 17, 3, 5, 29, 3, 41, 29274401541106533, 3, 35466995992275814,
        15763529630985069, 3, 7, 5, 3, 31, 19704279174327160, 3, 5, 7, 3, 13, 11, 3, 71, 13969729028729733, 3,
        19, 5, 3, 27832217010580368, 36311609900575632, 3, 5, 13, 3, 27339335158049695, 39302640156552086, 3,
        16678467193678758, 7, 3, 53, 5, 3, 67, 19, 3, 5, 28148555317619641, 3, 23, 17, 3, 7, 11, 3,
        54889740051753901, 5, 3, 13, 7, 3, 5, 29168896732015575, 3, 11, 47, 3, 17, 40779986509442012, 3,
        34024349749980134, 5, 3, 7, 26107602976222192, 3, 5, 24700534101093365, 3, 28078044836211706, 7, 3, 19,
        59, 3, 24876123098131463, 5, 3, 4188497207143431, 29, 3, 5, 41624596120939530, 3, 7, 23, 3, 11,
        29697059596545051, 3, 18860119450790946, 5, 3, 43] (by decide +kernel) (by decide +kernel))
      (cube_block 5585 5736 [
        3624972801223725, 3, 5, 10591726512090161, 3, 35713297313672243, 13, 3, 47, 16185735663234111, 3, 7, 5,
        3, 17, 11, 3, 5, 7, 3, 36698428600560721, 21113304394050608, 3, 41, 37, 3, 11, 5, 3, 27409708201323621,
        18367525366541414, 3, 5, 31, 3, 19, 20513368332512373, 3, 59, 7, 3, 38704076330052729, 5, 3,
        27937503857847426, 13, 3, 5, 11, 3, 32687300680428685, 23328178238499986, 3, 7, 19, 3,
        16009604416482462, 5, 3, 11, 7, 3, 5, 20830666562874533, 3, 17, 25615544672300205, 3, 18155737307393206,
        37191728141675689, 3, 13, 5, 3, 7, 73, 3, 5, 11506053104708810, 3, 26179081968364735, 7, 3, 23, 13, 3,
        39337595802856657, 5, 3, 33426568684842201, 53376789508336837, 3, 5, 46057857066249435, 3, 7,
        17875216874056935, 3, 37, 17, 3, 29, 5, 3, 24629826054827261, 41, 3, 5, 14039292469783814, 3, 13, 19, 3,
        21077811867856117, 11, 3, 7, 5, 3, 52672767074610434, 53341221790133516, 3, 5, 7, 3, 11, 31, 3, 43, 23,
        3, 71, 5, 3, 27832334053158195, 37, 3, 5, 20408488445881659, 3, 67, 47078546368834870, 3,
        34376234266570056, 7, 3, 41, 5, 3, 13, 17] (by decide +kernel) (by decide +kernel)))
      (glue_blocks 5736 5887 6038
      (cube_block 5736 5887 [
        3, 5, 15024662124637535, 3, 16044800595996004, 59, 3, 7, 29, 3, 19211303900097904, 5, 3,
        17628696496811378, 7, 3, 5, 19, 3, 61, 43, 3, 24981710573776263, 34728074767969670, 3,
        16572559738318222, 5, 3, 7, 11, 3, 5, 17874233341980060, 3, 21709652011593119, 7, 3, 13,
        11682346486082982, 3, 11, 5, 3, 17487325500452274, 27620783302782385, 3, 5, 23, 3, 7, 13, 3,
        39443417378696630, 43243303789178296, 3, 19, 5, 3, 37, 12807853406629330, 3, 5, 11, 3, 59,
        31667316796239320, 3, 17, 31, 3, 7, 5, 3, 11, 19, 3, 5, 7, 3, 79, 61, 3, 13301351581494776,
        14990057569201660, 3, 16009610863652358, 5, 3, 11400515023613452, 13, 3, 5, 47, 3, 50245715379957238,
        11, 3, 29802698630114838, 7, 3, 4012292951027233, 5, 3, 53, 26108766908526109, 3, 5, 17664069838777900,
        3, 48837741374713377, 14989786988326453, 3, 7, 15306647118130745, 3, 13, 5, 3, 17, 7, 3, 5, 71, 3, 29,
        35467151678713424, 3, 38176232378281555, 11, 3, 31, 5, 3, 7, 39689240908443232, 3, 5, 41624772203523682,
        3, 11, 7, 3, 28887492620168821, 73, 3, 15447060345728636, 5, 3, 18191276006616707, 43, 3] (by decide +kernel) (by decide +kernel))
      (cube_block 5887 6038 [
        5, 17, 3, 7, 36452213159538317, 3, 3907582721896069, 79, 3, 34095171620089492, 5, 3, 16255913277861538,
        16783673489764004, 3, 5, 13, 3, 17, 26741068771962542, 3, 11, 29063243764018868, 3, 7, 5, 3,
        16678527319027390, 14181292673543860, 3, 5, 7, 3, 36206683841769148, 23, 3, 29520802734583503, 19, 3,
        67, 5, 3, 13, 11, 3, 5, 9852412319477478, 3, 28571245589442275, 41, 3, 61, 7, 3, 11, 5, 3, 23, 53, 3, 5,
        34235779200331516, 3, 14109682689650440, 38176333290974980, 3, 7, 33250517978623755, 3, 17, 5, 3, 31, 7,
        3, 5, 11, 3, 23644783887560485, 25579930811215654, 3, 13, 47, 3, 43, 5, 3, 7, 29907966113984310, 3, 5,
        22836245553295161, 3, 25615059334442819, 7, 3, 30189536661778245, 50527478133763872, 3,
        17171105313763150, 5, 3, 33180430550314830, 17, 3, 5, 67, 3, 7, 11, 3, 53, 61, 3, 20197503543488358, 5,
        3, 10240941502082911, 29, 3, 5, 8375176566845305, 3, 31667973939769199, 27128320194916223, 3, 23, 43, 3,
        7, 5, 3, 19, 13, 3, 5, 7, 3, 73, 21111672317882270, 3, 21322800022826914, 11, 3, 9149575275622307, 5, 3,
        29, 17663700473491376, 3, 5] (by decide +kernel) (by decide +kernel)))))
      (glue_blocks 6038 6642 7246
      (glue_blocks 6038 6340 6642
      (glue_blocks 6038 6189 6340
      (cube_block 6038 6189 [
        19, 3, 11, 17, 3, 18964958540672962, 7, 3, 13, 5, 3, 16010046797262796, 29697511656370115, 3, 5, 37, 3,
        35115480815906771, 1655438236463059, 3, 7, 13, 3, 12949021458149348, 5, 3, 39337766532853730, 7, 3, 5,
        32934141028478956, 3, 30787419747233780, 71, 3, 11, 6405131973210106, 3, 19, 5, 3, 7, 38423229477564414,
        3, 5, 31, 3, 13, 7, 3, 32828507392978964, 42434069665820690, 3, 25157843968143392, 5, 3,
        32511503366631460, 11, 3, 5, 13, 3, 7, 17416972865515574, 3, 20407830255546425, 53, 3, 11, 5, 3, 17, 47,
        3, 5, 83, 3, 20583800428605521, 28324913107218510, 3, 11893724374937684, 1232648098787416, 3, 7, 5, 3,
        13, 11119071183745126, 3, 5, 7, 3, 22413381326778479, 79, 3, 19, 6264013309882486, 3, 9606370819354747,
        5, 3, 11, 11541661604294786, 3, 5, 17, 3, 31, 20724259815731344, 3, 19176203269877908, 7, 3, 23, 5, 3,
        59, 35502758038450327, 3, 5, 41167520331935898, 3, 17, 11, 3, 7, 37, 3, 20689099057606840, 5, 3,
        44439342648471733, 7, 3, 5, 28359626114183364, 3, 13054574583165128, 13, 3, 18472787488977103, 29, 3,
        23646548053700790, 5, 3, 7, 39407892621373655, 3, 5, 30013419379503329] (by decide +kernel) (by decide +kernel))
      (cube_block 6189 6340 [
        3, 19, 7, 3, 22203621570064602, 11, 3, 83, 5, 3, 14461558620893434, 15341886257017079, 3, 5,
        57001022473646308, 3, 7, 35220965221937410, 3, 29, 19, 3, 17, 5, 3, 29872826840658196, 13, 3, 5,
        16924372332130592, 3, 23, 19669191441396004, 3, 41, 44017160244310307, 3, 7, 5, 3, 43,
        38880419083989294, 3, 5, 7, 3, 28078148994838848, 16326300279157060, 3, 11, 22625442114515263, 3, 13, 5,
        3, 73, 17, 3, 5, 17804878194749782, 3, 29803243018170704, 47, 3, 43876585990861145, 7, 3,
        32758019438555495, 5, 3, 20443772676616555, 11, 3, 5, 53, 3, 16889219096850814, 19, 3, 7, 31, 3, 11, 5,
        3, 35678131205058956, 7, 3, 5, 27446011414491526, 3, 13, 27831895961612700, 3, 16291381119562145, 71, 3,
        39443629983969688, 5, 3, 7, 27479841788539311, 3, 5, 11, 3, 29, 7, 3, 47, 33918794504090046, 3,
        45037502740279741, 5, 3, 11, 41, 3, 5, 8234356403778002, 3, 7, 21111597145240025, 3, 17,
        16255950860628448, 3, 53, 5, 3, 13, 45319332048155102, 3, 5, 19, 3, 17980623972970994, 11, 3, 67,
        12350923641270780, 3, 7, 5, 3, 27339480114082309, 23, 3, 5, 7, 3] (by decide +kernel) (by decide +kernel)))
      (glue_blocks 6340 6491 6642
      (cube_block 6340 6491 [
        8093623210390034, 16889278139445782, 3, 26811552402354712, 18929838592537116, 3, 41, 5, 3, 37,
        17663317152412200, 3, 5, 29, 3, 71, 19036336597840430, 3, 13, 7, 3, 19, 5, 3, 17, 61, 3, 5, 79, 3, 11,
        13, 3, 7, 36206854552891975, 3, 19492863701332572, 5, 3, 23750844879221342, 7, 3, 5, 32511565643919974,
        3, 43630338305864291, 37, 3, 19985701538214515, 27831914214666868, 3, 35678370665869939, 5, 3, 7, 67, 3,
        5, 17, 3, 33848582516978312, 7, 3, 11, 23, 3, 12350931160183446, 5, 3, 10380934888960665, 13, 3, 5,
        52180234142659223, 3, 7, 32019941145359002, 3, 19, 25123216858690220, 3, 48028676909806242, 5, 3, 31,
        11, 3, 5, 41, 3, 7636083561870023, 42996783398466242, 3, 21393778637386439, 20619702066819785, 3, 7, 5,
        3, 47, 29, 3, 5, 7, 3, 83, 78674719188398777, 3, 17593211477275371, 13, 3, 16748546027041522, 5, 3,
        34623039210566384, 31, 3, 5, 11, 3, 37, 20724319936557830, 3, 73, 7, 3, 17, 5, 3, 11, 13547335096283925,
        3, 5, 23, 3, 13, 23856148893840162, 3, 7, 34025092774736672, 3, 45073619126563604, 5, 3,
        32300544228504368, 7, 3, 5, 13, 3, 26108295524168507] (by decide +kernel) (by decide +kernel))
      (cube_block 6491 6642 [
        11, 3, 24946488632324933, 19, 3, 23, 5, 3, 7, 17, 3, 5, 41941432644612942, 3, 37649047665488724, 7, 3,
        59, 21463135927481190, 3, 45811502017524578, 5, 3, 13, 26847221037970284, 3, 5, 46234164374942570, 3, 7,
        18542938260484990, 3, 10838258706953086, 11, 3, 79, 5, 3, 67, 43, 3, 5, 47, 3, 11, 73, 3,
        21956573980832667, 8727587222303641, 3, 7, 5, 3, 25193519029466023, 24314064356979623, 3, 5, 7, 3,
        30718068900311977, 17, 3, 13, 6756489291215807, 3, 29, 5, 3, 35292259550573492, 89, 3, 5,
        5102825951605713, 3, 23, 13, 3, 11, 7, 3, 37, 5, 3, 9641764571591654, 42609999061332958, 3, 5,
        33391119100818413, 3, 47, 53, 3, 7, 17944820039988220, 3, 35220754777846780, 5, 3, 19, 7, 3, 5,
        30330532932432903, 3, 23645017974256656, 67, 3, 21005784185156632, 25439905199698964, 3, 11, 5, 3, 7,
        13, 3, 5, 19, 3, 31, 7, 3, 34271336141599789, 29, 3, 43, 5, 3, 17, 44580392625943605, 3, 5, 11, 3, 7,
        59, 3, 43876809310352455, 32019804764484681, 3, 13, 5, 3, 11, 22907332639405136, 3, 5,
        10450615362204776, 3, 56789530770322522, 31] (by decide +kernel) (by decide +kernel))))
      (glue_blocks 6642 6944 7246
      (glue_blocks 6642 6793 6944
      (cube_block 6642 6793 [
        3, 29, 13, 3, 7, 5, 3, 89, 52989520911479916, 3, 5, 7, 3, 15517366811931785, 11, 3, 33004857651475589,
        43, 3, 19317950078071951, 5, 3, 18859592248112284, 19, 3, 5, 37191310469543070, 3, 13,
        40568866296706213, 3, 34869129011016873, 7, 3, 19704979245970605, 5, 3, 56050538718999721, 23, 3, 5, 13,
        3, 59, 4470368393737406, 3, 7, 11, 3, 40393119470138571, 5, 3, 83, 7, 3, 5, 31139630675539163, 3, 11,
        29, 3, 19, 17, 3, 11084175647323375, 5, 3, 7, 71, 3, 5, 18296622971598078, 3, 41, 7, 3,
        9148808621765896, 37, 3, 17, 5, 3, 38177098865652998, 16503348498478349, 3, 5, 27023003306177816, 3, 7,
        61, 3, 11, 31, 3, 50737784420644125, 5, 3, 24665962827855147, 53, 3, 5, 52461685532767529, 3, 43,
        27585962917541180, 3, 13, 23, 3, 7, 5, 3, 25615905454339401, 11, 3, 5, 7, 3, 19, 13, 3, 79,
        26073402142111068, 3, 11, 5, 3, 24454251018532204, 26072784727946606, 3, 5, 35678859205195115, 3,
        18965171127399802, 9747581828904312, 3, 18437392669128064, 7, 3, 71, 5, 3, 36206067530478982,
        38985757452907912, 3, 5, 11, 3, 42996728644777361, 37191548836558226, 3] (by decide +kernel) (by decide +kernel))
      (cube_block 6793 6944 [
        7, 54960137770710412, 3, 31, 5, 3, 11, 7, 3, 5, 59, 3, 35327030514398635, 17, 3, 19493359774250426,
        13300550574421438, 3, 32653219012392372, 5, 3, 7, 47, 3, 5, 23, 3, 33215401243915728, 7, 3, 17,
        24700616772335066, 3, 13, 5, 3, 7776865072362981, 37, 3, 5, 33391179222431211, 3, 7, 19, 3, 41, 13, 3,
        23, 5, 3, 53130443040404979, 33779748143871464, 3, 5, 29591468901447176, 3, 10098794187961872,
        19211460662408722, 3, 61, 11, 3, 7, 5, 3, 32371523919361560, 83, 3, 5, 7, 3, 11, 52462408131622421, 3,
        7391059973420579, 33285979379840560, 3, 21674557845452345, 5, 3, 17, 29, 3, 5, 13, 3, 32265387781731912,
        21990972370368078, 3, 20865826224977486, 7, 3, 18402472441919063, 5, 3, 31, 36944899610883675, 3, 5, 19,
        3, 35045290313004643, 34235804970661478, 3, 7, 53, 3, 73, 5, 3, 13, 7, 3, 5, 17, 3, 23,
        20689792699119239, 3, 41941265126569607, 61, 3, 89, 5, 3, 7, 11, 3, 5, 71, 3, 17, 7, 3,
        25650872916620968, 12209854364890798, 3, 11, 5, 3, 42785628858234545, 30506122996233911, 3, 5,
        15096025146799799, 3, 7, 37, 3, 13] (by decide +kernel) (by decide +kernel)))
      (glue_blocks 6944 7095 7246
      (cube_block 6944 7095 [
        18754086367475404, 3, 51159693005829830, 5, 3, 3976968992011989, 19, 3, 5, 11, 3, 42398709196863195, 13,
        3, 15798623816955624, 17, 3, 7, 5, 3, 11, 21428667733620467, 3, 5, 7, 3, 29803337490151154,
        55628393873749747, 3, 29098587056027396, 73, 3, 17, 5, 3, 23, 59, 3, 5, 19211425236498202, 3,
        25861709641234204, 11, 3, 19, 7, 3, 29, 5, 3, 71, 13, 3, 5, 67, 3, 79, 29415379553924923, 3, 7,
        37965181980915519, 3, 36065274194769732, 5, 3, 29028018590201677, 7, 3, 5, 31, 3, 37, 17979984025532252,
        3, 31526296911394654, 11, 3, 13, 5, 3, 7, 23, 3, 5, 18015201680602996, 3, 11, 7, 3, 21041461413525372,
        13, 3, 61, 5, 3, 59, 45494990841460612, 3, 5, 41, 3, 7, 43, 3, 23, 29, 3, 46972797818451865, 5, 3,
        27340050285016992, 6581130073683877, 3, 5, 53, 3, 13, 17, 3, 11, 19, 3, 7, 5, 3, 28359737791723460,
        16643619981834181, 3, 5, 7, 3, 31, 25580583645296591, 3, 17, 79, 3, 21920635833595870, 5, 3, 41, 11, 3,
        5, 14039437423458284, 3, 34939674929739754, 22273105546295279, 3, 14778311379138550, 7] (by decide +kernel) (by decide +kernel))
      (cube_block 7095 7246 [
        3, 11, 5, 3, 13, 30013718947903488, 3, 5, 43102363380398081, 3, 41449334604412927, 31, 3, 7, 83, 3, 53,
        5, 3, 30998732120078365, 7, 3, 5, 11, 3, 73, 19, 3, 46691251973634090, 19880223586990131, 3, 37, 5, 3,
        7, 5419308130023488, 3, 5, 39794865968363584, 3, 37191974037305405, 7, 3, 13, 20690295208687690, 3,
        26072547449813077, 5, 3, 47, 30647196577708120, 3, 5, 31773836281198675, 3, 7, 11, 3, 31772610059155564,
        26425161030744170, 3, 97, 5, 3, 19, 31210439647967347, 3, 5, 17, 3, 29, 41, 3, 31, 27832690536986758, 3,
        7, 5, 3, 37895229832640657, 43, 3, 5, 7, 3, 17, 21992043958778015, 3, 89, 11, 3, 23, 5, 3,
        6826686235556022, 13, 3, 5, 73, 3, 11, 56684103313176752, 3, 28816954232125639, 7, 3, 25509585687296205,
        5, 3, 60061842730432705, 24419456409811154, 3, 5, 6159317041133778, 3, 42855891291715803,
        28746749782046944, 3, 7, 17, 3, 13, 5, 3, 61, 7, 3, 5, 29, 3, 14321609251174650, 57986218182850793, 3,
        11, 13, 3, 17, 5, 3, 7, 19, 3, 5, 47, 3, 25122858236393754, 7, 3, 13793139307428130, 12983932028434724,
        3] (by decide +kernel) (by decide +kernel))))))
      (glue_blocks 7246 8454 9662
      (glue_blocks 7246 7850 8454
      (glue_blocks 7246 7548 7850
      (glue_blocks 7246 7397 7548
      (cube_block 7246 7397 [
        38423096343935264, 5, 3, 31034290155174184, 11, 3, 5, 97, 3, 7, 23680149718612283, 3, 23398361211222336,
        27586672669767990, 3, 11, 5, 3, 10029472345045316, 17, 3, 5, 13, 3, 53, 37930093152418134, 3, 19, 37, 3,
        7, 5, 3, 18543998054218083, 61, 3, 5, 7, 3, 47, 13864820161952108, 3, 34587310435580282, 41, 3,
        40604403936213371, 5, 3, 11, 32018882423273864, 3, 5, 36593447809366408, 3, 33391006366054802, 23, 3,
        40322881724430739, 7, 3, 28466560054114703, 5, 3, 29239410428393892, 29, 3, 5, 14110399943522731, 3,
        16468465844074918, 11, 3, 7, 15306091995445690, 3, 42468980259436982, 5, 3, 23, 7, 3, 5,
        29486931563067834, 3, 19, 15974591841024466, 3, 13, 59, 3, 43349007225862610, 5, 3, 7,
        22941639753906657, 3, 5, 32758199841339877, 3, 48133829490620902, 7, 3, 37, 11, 3, 47113693150394864, 5,
        3, 31, 24031677756094978, 3, 5, 83, 3, 7, 89, 3, 21007633173559806, 9887730907527700, 3,
        23750877094394389, 5, 3, 27410076506176026, 23, 3, 5, 49717372114385435, 3, 45178267087092259, 53, 3,
        68541468635773460, 47, 3, 7, 5, 3, 17, 13, 3, 5, 7, 3, 43, 20935461617416778, 3, 11, 46234497263974975,
        3, 5243824360602194] (by decide +kernel) (by decide +kernel))
      (cube_block 7397 7548 [
        5, 3, 28324420265359961, 67, 3, 5, 41589477229017692, 3, 32511685888096867, 19, 3, 14989870739962474, 7,
        3, 13, 5, 3, 23327965631658616, 11, 3, 5, 17, 3, 71, 49752794883013239, 3, 7, 13, 3, 11, 5, 3, 53, 7, 3,
        5, 43, 3, 17, 51582120214510233, 3, 44720828354837154, 23, 3, 83, 5, 3, 7, 16713415349484214, 3, 5, 11,
        3, 13, 7, 3, 41, 101, 3, 42539521868937924, 5, 3, 11, 31420824321440466, 3, 5, 13, 3, 7,
        68436084067941060, 3, 13547332951980770, 17, 3, 49260640999848660, 5, 3, 79, 41554067387857645, 3, 5,
        31, 3, 7249871511730933, 11, 3, 33005025165818615, 29, 3, 7, 5, 3, 13, 28747459511958281, 3, 5, 7, 3,
        33320927519882007, 37, 3, 33074443647236894, 36734243278273306, 3, 19, 5, 3, 44157819377466149,
        70899033069533968, 3, 5, 23, 3, 7636374542957366, 59, 3, 29, 7, 3, 28043352234736449, 5, 3, 43, 17, 3,
        5, 14815003295234883, 3, 11, 36452273287969621, 3, 7, 46691539764329299, 3, 23, 5, 3, 67, 7, 3, 5,
        19457823205112688, 3, 31, 13, 3, 47711557991807858, 97, 3, 23645161855400830, 5] (by decide +kernel) (by decide +kernel)))
      (glue_blocks 7548 7699 7850
      (cube_block 7548 7699 [
        3, 7, 15025223678081925, 3, 5, 79, 3, 101, 7, 3, 11, 29274708640775063, 3, 25333829166807965, 5, 3,
        5982972122381216, 14180803043179427, 3, 5, 56402486597139357, 3, 7, 17, 3, 30928798238849968,
        18684706545384370, 3, 41, 5, 3, 49541112066587576, 11, 3, 5, 16256347071691721, 3, 61,
        15307743411289022, 3, 17, 46233753167576014, 3, 7, 5, 3, 39900376124505052, 15095013678758882, 3, 5, 7,
        3, 23, 67, 3, 103, 46445069831945196, 3, 13, 5, 3, 18472954995063805, 44580647100857330, 3, 5, 11, 3,
        19, 22168899982834677, 3, 22378850871360524, 7, 3, 24771881027222540, 5, 3, 11, 26777431043849235, 3, 5,
        89, 3, 36593506853108769, 73, 3, 7, 19, 3, 3379082700962866, 5, 3, 17, 7, 3, 5, 35502622723193917, 3,
        13, 11, 3, 43, 30366252016254019, 3, 21183778375482426, 5, 3, 7, 47113816647023695, 3, 5, 13, 3,
        26636143777627232, 7, 3, 20056907791285348, 31, 3, 21429179904572521, 5, 3, 23, 15552996786682997, 3, 5,
        17, 3, 7, 10135097401687164, 3, 24630370431450246, 11, 3, 37, 5, 3, 13, 21851658677140619, 3, 5, 59, 3,
        11, 19, 3, 14637625434848422, 53, 3, 7, 5, 3] (by decide +kernel) (by decide +kernel))
      (cube_block 7699 7850 [
        41, 27164211083394221, 3, 5, 7, 3, 30365112769723581, 103, 3, 47, 25580738247408833, 3, 79, 5, 3,
        16362867630881990, 23, 3, 5, 37, 3, 17980385599241435, 37508226451061975, 3, 11, 7, 3, 31, 5, 3, 19,
        46057864565472490, 3, 5, 53412156398353637, 3, 67, 13, 3, 7, 19844823390731522, 3, 17, 5, 3,
        50140003375758586, 7, 3, 5, 19, 3, 17699881276914958, 37859654614826263, 3, 18859999190957341,
        3977371644968221, 3, 11, 5, 3, 7, 37965490131287335, 3, 5, 22906738862341421, 3, 35574346552818969, 7,
        3, 61, 34200953456114999, 3, 15482053584338242, 5, 3, 29, 13, 3, 5, 11, 3, 7, 41, 3, 22589203330514266,
        23, 3, 19, 5, 3, 11, 79, 3, 5, 36311557282184555, 3, 7179272985132398, 18156493221051762, 3,
        42609659753119091, 7319314694815098, 3, 7, 5, 3, 29731814479674755, 19, 3, 5, 7, 3, 27903568235511170,
        11, 3, 33848404282785172, 13, 3, 18121327089073562, 5, 3, 31, 43, 3, 5, 34446967026957734, 3,
        15658421055176108, 17, 3, 46727308259769760, 7, 3, 32758208442219957, 5, 3, 49084001888124343, 97, 3, 5,
        42539533649395138, 3, 13, 27339661589200331, 3, 7, 11, 3, 71, 5, 3, 47] (by decide +kernel) (by decide +kernel))))
      (glue_blocks 7850 8152 8454
      (glue_blocks 7850 8001 8152
      (cube_block 7850 8001 [
        7, 3, 5, 13, 3, 11, 83, 3, 101, 18227730610240999, 3, 29, 5, 3, 7, 59, 3, 5, 28852467168624130, 3,
        74382045417356780, 7, 3, 37965404244786697, 14778364001304080, 3, 23, 5, 3, 13, 20724476705357340, 3, 5,
        19001204838645278, 3, 7, 32019008044678694, 3, 11, 13758040827575854, 3, 18227441785912875, 5, 3, 17,
        89, 3, 5, 13722859671535168, 3, 19, 107, 3, 37, 41, 3, 7, 5, 3, 40322703468772946, 11, 3, 5, 7, 3,
        32019336608562782, 12915079413677654, 3, 13, 19, 3, 11, 5, 3, 59, 28641277199761012, 3, 5, 17, 3,
        15306141390978688, 13, 3, 57142016580664943, 7, 3, 67, 5, 3, 83, 37, 3, 5, 11, 3, 17, 39514031983935127,
        3, 7, 43, 3, 61, 5, 3, 11, 7, 3, 5, 54431931947171503, 3, 13512763834252981, 43172840573615798, 3,
        15975366020775614, 34974619876212416, 3, 18015319786831560, 5, 3, 7, 13, 3, 5, 23891939926752977, 3,
        30507233247149772, 7, 3, 26600630862528222, 17, 3, 29803358979374811, 5, 3, 89, 31562924387253981, 3, 5,
        71, 3, 7, 23, 3, 9712938625810166, 36664470440918770, 3, 13, 5, 3, 31421747758874368, 34552887364697861] (by decide +kernel) (by decide +kernel))
      (cube_block 8001 8152 [
        3, 5, 67, 3, 31, 29, 3, 107, 11, 3, 7, 5, 3, 19, 103, 3, 5, 7, 3, 11, 15552444875947830, 3,
        29555938781609785, 10310001348558652, 3, 22553964209913664, 5, 3, 97, 17, 3, 5, 19, 3, 13, 31, 3,
        9606759514652502, 7, 3, 49259863621648214, 5, 3, 25791783275347808, 65868199369424705, 3, 5, 13, 3, 109,
        37, 3, 7, 60307946528358250, 3, 27831941061295995, 5, 3, 71, 7, 3, 5, 56648713860136828, 3, 53,
        38035717149704076, 3, 41, 73, 3, 19, 5, 3, 7, 11, 3, 5, 43, 3, 43454426129285029, 7, 3, 23, 47, 3, 11,
        5, 3, 20021457133977531, 19, 3, 5, 29, 3, 7, 37226921126969284, 3, 17, 32933977820217295, 3, 59, 5, 3,
        16468182368174038, 83, 3, 5, 11, 3, 32512068135665635, 29943125809151976, 3, 13, 58091397666488289, 3,
        7, 5, 3, 11, 47113790886035442, 3, 5, 7, 3, 37, 13, 3, 19, 23, 3, 47, 5, 3, 61, 37683977560047638, 3, 5,
        17488531310329882, 3, 31210890626351127, 11, 3, 21393297602166825, 7, 3, 9325113812926511, 5, 3, 17, 41,
        3] (by decide +kernel) (by decide +kernel)))
      (glue_blocks 8152 8303 8454
      (cube_block 8152 8303 [
        5, 27832176210100284, 3, 62911859579732015, 19668956290203716, 3, 7, 109, 3, 101, 5, 3, 43, 7, 3, 5,
        44791116592758871, 3, 25122772336689247, 53, 3, 25650862196801635, 11, 3, 10592579065364580, 5, 3, 7,
        29, 3, 5, 17, 3, 11, 7, 3, 83, 14180737545519236, 3, 13, 5, 3, 41871113262809226, 61, 3, 5, 23, 3, 7,
        71, 3, 43454961924456597, 13, 3, 20937876466188425, 5, 3, 29, 1302827864539312, 3, 5, 17206073867681974,
        3, 73, 38458007990223032, 3, 11, 59, 3, 7, 5, 3, 53, 47, 3, 5, 7, 3, 13, 22518885051121882, 3,
        15130713452855516, 17, 3, 37, 5, 3, 20443534307148008, 11, 3, 5, 13, 3, 41061430330999027,
        10663172215750893, 3, 16573079433789691, 7, 3, 11, 5, 3, 32968812164858118, 32476941770670340, 3, 5,
        46797656576540928, 3, 42293330047516941, 19, 3, 7, 79, 3, 53376829226795283, 5, 3, 13, 7, 3, 5, 11, 3,
        60449043727958303, 17136486808863024, 3, 59, 31069321001320758, 3, 15518133461369145, 5, 3, 7, 17, 3, 5,
        73, 3, 23, 7, 3, 43, 47218899454640467, 3, 29, 5, 3, 19, 27339401725002083, 3, 5] (by decide +kernel) (by decide +kernel))
      (cube_block 8303 8454 [
        4646178583593317, 3, 7, 11, 3, 13, 13335868089352566, 3, 19529013375713654, 5, 3, 41, 31, 3, 5, 19, 3,
        97, 13, 3, 41168545750335867, 103, 3, 7, 5, 3, 107, 53, 3, 5, 7, 3, 48662624823787924, 17, 3, 67, 11, 3,
        24208209520345524, 5, 3, 18156094850744764, 44652338671239576, 3, 5, 113, 3, 11, 28817875508281796, 3,
        17, 7, 3, 19, 5, 3, 23, 13, 3, 5, 101, 3, 34939916514279904, 47, 3, 7, 48767299605971430, 3,
        13793264929227250, 5, 3, 21393808707830260, 7, 3, 5, 61, 3, 44087577316213247, 8974134452765182, 3, 11,
        37, 3, 13, 5, 3, 7, 8586001478271512, 3, 5, 24946573438599710, 3, 30471631191622171, 7, 3,
        34481921613414950, 13, 3, 23082153911763501, 5, 3, 17, 11, 3, 5, 31, 3, 7, 32511994047349310, 3, 19, 71,
        3, 11, 5, 3, 59604803473654334, 30119167908725330, 3, 5, 44474512005972565, 3, 13, 23962462228398682, 3,
        23, 89, 3, 7, 5, 3, 73, 31738072082661997, 3, 5, 7, 3, 55065432125817458, 29, 3, 43982959434809970,
        25581354577248889, 3, 52778191326626432, 5, 3, 11, 32019406409482892, 3, 5, 24384297813426835] (by decide +kernel) (by decide +kernel)))))
      (glue_blocks 8454 9058 9662
      (glue_blocks 8454 8756 9058
      (glue_blocks 8454 8605 8756
      (cube_block 8454 8605 [
        3, 17, 42997335318413970, 3, 37, 7, 3, 113, 5, 3, 13, 43, 3, 5, 22413358776107700, 3, 19, 11, 3, 7, 23,
        3, 38423201583121085, 5, 3, 19529446085509826, 7, 3, 5, 10345682867438288, 3, 71, 109, 3,
        50808056510071508, 17, 3, 36311617419330271, 5, 3, 7, 37, 3, 5, 15658513385308910, 3, 61, 7, 3, 13, 11,
        3, 17, 5, 3, 31984886683222779, 47430811024343801, 3, 5, 24841880390845194, 3, 7, 13, 3, 89, 41, 3,
        34411941557158682, 5, 3, 26354497008648994, 48696929771602719, 3, 5, 29, 3, 103, 38774951886832428, 3,
        19846031343338287, 31280528158966580, 3, 7, 5, 3, 67, 17, 3, 5, 7, 3, 46972875169743685, 19, 3, 11,
        26425383304250192, 3, 43, 5, 3, 47, 13, 3, 5, 40288535954211673, 3, 41, 61, 3, 31, 7, 3, 23, 5, 3, 37,
        11, 3, 5, 59, 3, 36417553868997508, 30576578708194186, 3, 7, 47957862553764748, 3, 11, 5, 3, 19, 7, 3,
        5, 22483738258883492, 3, 7354566708970408, 17, 3, 67415549383623580, 13, 3, 2359237348705199, 5, 3, 7,
        30189514121462714, 3, 5, 11, 3] (by decide +kernel) (by decide +kernel))
      (cube_block 8605 8756 [
        16748748965135302, 7, 3, 17, 15940394243933129, 3, 97, 5, 3, 11, 29, 3, 5, 34728236915082206, 3, 7,
        10346765201949656, 3, 29838534747538401, 36769677829260260, 3, 28360305794696172, 5, 3,
        31491185574757364, 20056055240737784, 3, 5, 13, 3, 23, 11, 3, 1865812176913416, 32019306541138951, 3, 7,
        5, 3, 29, 17065413680219158, 3, 5, 7, 3, 107, 14286151074563105, 3, 73, 34939374277510182, 3, 31, 5, 3,
        13, 19, 3, 5, 26178585890767928, 3, 25581578996696112, 101, 3, 37613266308973634, 7, 3,
        27411040715654206, 5, 3, 19634495621547085, 74311939711386682, 3, 5, 33637768333870165, 3, 11, 23, 3, 7,
        16010529986233441, 3, 83, 5, 3, 16959827286934638, 7, 3, 5, 17, 3, 47, 89, 3, 13, 45952451053110396, 3,
        53, 5, 3, 7, 50033968142075014, 3, 5, 97, 3, 17, 7, 3, 11, 23363858674762910, 3, 28535674682721443, 5,
        3, 47183738718536869, 38669536211158181, 3, 5, 43, 3, 7, 73, 3, 23540204662211767, 37508763309032628, 3,
        29, 5, 3, 29311236255728824, 11, 3, 5, 79, 3, 67, 17980678737577172, 3, 42891418180895957, 17, 3, 7, 5,
        3, 31, 13, 3, 5, 7, 3, 19] (by decide +kernel) (by decide +kernel)))
      (glue_blocks 8756 8907 9058
      (cube_block 8756 8907 [
        28853131817075950, 3, 23610170744685814, 33743524406478069, 3, 17, 5, 3, 40182503917733117, 41, 3, 5,
        11, 3, 23644818246026512, 44228161280361741, 3, 23, 7, 3, 13, 5, 3, 11, 31, 3, 5, 40569670546015521, 3,
        89, 11928527571895600, 3, 7, 13, 3, 37, 5, 3, 22870676174292288, 7, 3, 5, 42469453755663681, 3, 113, 11,
        3, 23715500530517329, 22731178852500813, 3, 41, 5, 3, 7, 58056424789493075, 3, 5, 109, 3, 13, 7, 3, 29,
        23, 3, 32476285692790133, 5, 3, 27199263383831928, 73889526490842470, 3, 5, 13, 3, 7, 19, 3,
        69315685883659640, 11, 3, 47, 5, 3, 103, 71, 3, 5, 52145080924259738, 3, 11, 17, 3, 51159723067590054,
        2323693272024492, 3, 7, 5, 3, 13, 43173344127468977, 3, 5, 7, 3, 53, 23152114645616070, 3, 17, 107, 3,
        61, 5, 3, 19, 43559905154155987, 3, 5, 31, 3, 12210494320526816, 29, 3, 11, 7, 3, 53024700957443558, 5,
        3, 21815764559513074, 18156638170007028, 3, 5, 19, 3, 47184110218790393, 29028465278764544, 3, 7,
        20161631976343048, 3, 79, 5, 3, 59569164886984199, 7, 3, 5, 47570869875033621, 3, 29, 13] (by decide +kernel) (by decide +kernel))
      (cube_block 8907 9058 [
        3, 30049366124021278, 41765245533865507, 3, 11, 5, 3, 7, 61891697442211362, 3, 5, 14356261048469048, 3,
        50772965563876916, 7, 3, 16502774044214849, 29803133481633342, 3, 19, 5, 3, 41, 47, 3, 5, 11, 3, 7,
        17628340021151324, 3, 43, 37, 3, 67, 5, 3, 11, 13, 3, 5, 17, 3, 40428897619265136, 38424325791434339, 3,
        22168823743923823, 34024495797159550, 3, 7, 5, 3, 46550598266701444, 21463443008079500, 3, 5, 7, 3, 17,
        11, 3, 52250892799657618, 101, 3, 13, 5, 3, 52004277931296417, 79, 3, 5, 23433738854647472, 3, 23, 43,
        3, 19, 7, 3, 59, 5, 3, 14638226726536900, 32089874997331652, 3, 5, 26988025094293195, 3,
        29310409482880717, 29274808490575570, 3, 7, 11, 3, 30295344248506075, 5, 3, 25580287279056611, 7, 3, 5,
        67, 3, 11, 41, 3, 37, 15411792215066360, 3, 17, 5, 3, 7, 29169043840124675, 3, 5, 13, 3,
        34974569398257420, 7, 3, 31, 74734267055458046, 3, 109, 5, 3, 32405950229530399, 28184247582181151, 3,
        5, 13547031232988968, 3, 7, 30436626142381862, 3, 11, 14919192759912244, 3, 24877345025214258, 5, 3, 13,
        17, 3, 5, 71, 3, 8093473957693258, 63861678705887039, 3] (by decide +kernel) (by decide +kernel))))
      (glue_blocks 9058 9360 9662
      (glue_blocks 9058 9209 9360
      (cube_block 9058 9209 [
        45811505254647628, 19, 3, 7, 5, 3, 40956473162024789, 11, 3, 5, 7, 3, 101, 47, 3, 24033725386671965,
        31772642278655855, 3, 11, 5, 3, 29, 25474400226559868, 3, 5, 46867519609522042, 3, 20444152789649280,
        22801387610163075, 3, 13, 7, 3, 73, 5, 3, 40393173163362196, 23, 3, 5, 11, 3, 48344893862561695, 13, 3,
        7, 59, 3, 20865276484044720, 5, 3, 11, 7, 3, 5, 12351258652657596, 3, 22625058791638976, 19, 3, 17,
        53693543329679295, 3, 31, 5, 3, 7, 53, 3, 5, 16574071574611924, 3, 23293346036303839, 7, 3, 79, 41, 3,
        17699569893033960, 5, 3, 113, 13, 3, 5, 32512229206181877, 3, 7, 27690969495422976, 3, 103,
        14848853001619462, 3, 41801384476002303, 5, 3, 19, 58091549053077510, 3, 5, 17101435575945236, 3,
        10592656372385813, 37, 3, 59, 11, 3, 7, 5, 3, 17, 22800366485162032, 3, 5, 7, 3, 11, 57599585218611240,
        3, 53, 13, 3, 27831698398103622, 5, 3, 83, 107, 3, 5, 18262007682287699, 3, 50315282067048529,
        50808095170644051, 3, 97, 7, 3, 43, 5, 3, 79026808786470992, 38458200179624040, 3, 5, 17, 3, 13,
        55628236038457457, 3, 7] (by decide +kernel) (by decide +kernel))
      (cube_block 9209 9360 [
        67, 3, 19, 5, 3, 31, 7, 3, 5, 13, 3, 17, 7496127756159122, 3, 13969550783203481, 29, 3,
        34059857321576606, 5, 3, 7, 11, 3, 5, 23, 3, 37, 7, 3, 22907161920489649, 43, 3, 11, 5, 3, 13, 31, 3, 5,
        3766809799936198, 3, 7, 103, 3, 29, 17, 3, 23, 5, 3, 47, 47430343938427101, 3, 5, 11, 3,
        34552263528171756, 71, 3, 19, 40358629817010413, 3, 7, 5, 3, 11, 59358055435454712, 3, 5, 7, 3,
        12491816819247371, 59, 3, 13, 53, 3, 36699153376594195, 5, 3, 41238678259878160, 97, 3, 5, 61, 3,
        44967494775294244, 11, 3, 41, 7, 3, 33742959595866421, 5, 3, 33990424895080754, 17, 3, 5,
        26917502808967490, 3, 73, 29, 3, 7, 19352437590116688, 3, 22801636706797901, 5, 3, 89, 7, 3, 5,
        30787747230599520, 3, 19, 41239538317740360, 3, 58267155208358244, 11, 3, 19845521322920304, 5, 3, 7,
        13, 3, 5, 31, 3, 11, 7, 3, 67, 19, 3, 37, 5, 3, 29204273303243157, 83, 3, 5, 47, 3, 7, 17, 3, 109,
        10802688861817258] (by decide +kernel) (by decide +kernel)))
      (glue_blocks 9360 9511 9662
      (cube_block 9360 9511 [
        3, 13, 5, 3, 50773374688676263, 113, 3, 5, 43, 3, 79, 23, 3, 11, 13, 3, 7, 5, 3, 38422617461836240, 41,
        3, 5, 7, 3, 55874611505875412, 26038472255359450, 3, 21533752713726436, 26847699930696160, 3, 127, 5, 3,
        23, 11, 3, 5, 29, 3, 13, 19, 3, 27024085633452535, 7, 3, 11, 5, 3, 70898833337567742, 67, 3, 5, 13, 3,
        61, 38493039875475994, 3, 7, 42223629161777687, 3, 41, 5, 3, 17, 7, 3, 5, 11, 3, 54396871056116273, 31,
        3, 83, 25016940052400704, 3, 27198408695368260, 5, 3, 7, 23, 3, 5, 53, 3, 42012454223661643, 7, 3,
        58126451006687828, 79, 3, 46551996271839819, 5, 3, 43, 61680797407365718, 3, 5, 17, 3, 7, 11, 3, 23,
        45213425694755448, 3, 26495626428861052, 5, 3, 20690506734619264, 42539715112290947, 3, 5,
        38141590218984074, 3, 17, 61, 3, 13, 71, 3, 7, 5, 3, 97, 29, 3, 5, 7, 3, 38422860127783597, 13, 3, 31,
        11, 3, 19, 5, 3, 19528889888492224, 57493143059352252, 3, 5, 41, 3, 11, 107, 3, 43243086904347344, 7, 3] (by decide +kernel) (by decide +kernel))
      (cube_block 9511 9662 [
        16643582389177049, 5, 3, 29, 19, 3, 5, 127, 3, 28359473646455532, 55910216748714723, 3, 7, 31, 3, 17, 5,
        3, 73, 7, 3, 5, 62067678372383479, 3, 16116027266550536, 62032120342170369, 3, 11, 27622619383286529, 3,
        47, 5, 3, 7, 49928570700516119, 3, 5, 34729149608282908, 3, 71, 7, 3, 19, 25019188453329691, 3, 13, 5,
        3, 29696833052199737, 11, 3, 5, 21780118475000642, 3, 7, 23644801080249160, 3, 37, 13, 3, 11, 5, 3,
        34306686939810643, 101, 3, 5, 23, 3, 34095893173816156, 97, 3, 43, 17558585450679146, 3, 7, 5, 3,
        60766181934779235, 42892680911178597, 3, 5, 7, 3, 13, 64319299956689782, 3, 61, 83, 3, 23, 5, 3, 11, 37,
        3, 5, 13, 3, 19, 17, 3, 107, 7, 3, 8445857770687402, 5, 3, 58443800799333282, 34236625298410412, 3, 5,
        38669129262713783, 3, 55170863928134582, 11, 3, 7, 19, 3, 36417772910365636, 5, 3, 13, 7, 3, 5,
        51089371505150931, 3, 44826338523335641, 46516120410508243, 3, 32406030763215841, 28324325776575460, 3,
        24983001217059810, 5, 3, 7, 19458843270138860, 3, 5, 58936048049245163, 3, 53, 7, 3, 28571531223288828,
        11, 3, 32477501187148797] (by decide +kernel) (by decide +kernel))))))))
    have ht : t = 141 + 2*((t-141)/2) := by omega
    rw [ht]
    apply cover _ (Nat.zero_le _) (by omega)
    intro j low oj small
    exact ih j (by omega) low (by omega) oj

private theorem small_cube_quotient {n t p : ℕ} (h8 : ¬ 8 ∣ n)
    (crit : ∀ r m : ℕ, r.Prime → n = m*r^3 → m ∈ S ∧ m ≤ 7373170279850)
    (hp : p.Prime) (he : n = t^3*p^3) : t ≤ 139 := by
  obtain ⟨bad, ub⟩ := crit p _ hp he
  have odd : t % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
    apply h8
    rw [he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 3) _
  have hi : t ≤ 19463 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 19464 ≤ t by omega) 3
    omega
  by_contra! h
  exact odd_cube_band (by omega) hi odd bad

/-- If n itself is a cube, deleting either prime cube leaves a cube
whose base is at most 139. Even when the primes coincide, the product
of these two bases is at least the original base. -/
theorem critical_not_cube {n : ℕ} (hn : 7373170279850 < n) (h8 : ¬ 8 ∣ n)
    (pair : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p^3*q^3 ∣ n)
    (crit : ∀ r m : ℕ, r.Prime → n = m*r^3 → m ∈ S ∧ m ≤ 7373170279850) :
    ¬ ∃ t : ℕ, n = t^3 := by
  rintro ⟨t, rfl⟩
  obtain ⟨p,q,hp,hq,hd⟩ := pair
  rw [← mul_pow] at hd
  obtain ⟨v, hv⟩ := (Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp hd
  have h1 := small_cube_quotient h8 crit hp (t := q*v) (by rw [hv]; ring)
  have h2 := small_cube_quotient h8 crit hq (t := p*v) (by rw [hv]; ring)
  have vp : 0 < v := by
    by_contra! h
    have : t = 0 := by rw [hv, show v = 0 by omega, mul_zero]
    rw [this] at hn
    contradiction
  have bound : t ≤ 139 * 139 := by
    calc
      t ≤ t*v := Nat.le_mul_of_pos_right _ vp
      _ = (q*v)*(p*v) := by rw [hv]; ring
      _ ≤ 139 * 139 := Nat.mul_le_mul h1 h2
  exact hn.not_ge ((Nat.pow_le_pow_left bound 3).trans (by decide))

/-- Only two odd primes at most 15448 and a residual factor v ≥ 2
need be searched. In particular the top half of the old band is empty.
Both immediate quotients must be exceptions, even for p = q. -/
theorem H3_of_pairs
    (h : ∀ v p q : ℕ, 2 ≤ v → p.Prime → q.Prime → p ≤ 15448 → q ≤ 15448 →
      v*p^3 ∈ S → v*q^3 ∈ S → v*p^3 ≤ 7373170279850 → v*q^3 ≤ 7373170279850 →
      7373170279850 < v*(p*q)^3 → 2*(v*(p*q)^3) ≤ 7373170279850^2 →
      ¬ 8 ∣ v*(p*q)^3 → (¬ ∃ t : ℕ, v = t^3) →
      (∀ r m : ℕ, r.Prime → v*(p*q)^3 = m*r^3 → m ∈ S ∧ m ≤ 7373170279850) →
      v*(p*q)^3 ∉ S) : H3 := by
  intro n hn _ h8 pair crit
  have nc := critical_not_cube hn h8 pair crit
  obtain ⟨p,q,hp,hq,hd⟩ := pair
  rw [← mul_pow] at hd
  obtain ⟨v, hv⟩ := hd
  have e : n = v*(p*q)^3 := hv.trans (mul_comm _ _)
  have noncube : ¬ ∃ t : ℕ, v = t^3 := by
    rintro ⟨t,rfl⟩
    exact nc ⟨t*(p*q),by rw [e, mul_pow t]⟩
  have low : 2 ≤ v := by
    by_contra! hv'
    rcases (show v = 0 ∨ v = 1 by omega) with h0 | h1
    · exact noncube ⟨0,h0⟩
    · exact noncube ⟨1,h1⟩
  obtain ⟨bp, up⟩ := crit q (v*p^3) hq (by rw [e]; ring)
  obtain ⟨bq, uq⟩ := crit p (v*q^3) hp (by rw [e]; ring)
  have bound (r : ℕ) (u : v*r^3 ≤ 7373170279850) : r ≤ 15448 := by
    by_contra! h
    have := Nat.mul_le_mul low (Nat.pow_le_pow_left (show 15449 ≤ r by omega) 3)
    omega
  have top : 2*n ≤ 7373170279850^2 := by
    calc
      2*n ≤ v*n := Nat.mul_le_mul_right _ low
      _ = (v*p^3)*(v*q^3) := by rw [e]; ring
      _ ≤ 7373170279850^2 := by rw [pow_two]; exact Nat.mul_le_mul up uq
  rw [e] at hn top h8 crit ⊢
  exact h v p q low hp hq (bound p up) (bound q uq) bp bq up uq hn top h8 noncube crit

end OMA.R_oeis_a057905_R1_H2_R1_H1_R1
