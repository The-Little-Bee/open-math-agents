import OMAReductions.R_oeis_a057905_R1_H2_R1
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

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

end OMA.R_oeis_a057905_R1_H2_R1_H1_R1
