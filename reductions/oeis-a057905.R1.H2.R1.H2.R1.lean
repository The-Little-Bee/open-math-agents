import OMAReductions.R_oeis_a057905_R1_H2_R1
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Nat.Sqrt

-- Credit: @The-Little-Bee with Codex.
-- Finite step of @John-A-McMahon's scaling reduction in PR #150603.
namespace OMA.R_oeis_a057905_R1_H2_R1_H2_R1

open OMA.S_oeis_a057905

/-- A common centre gives four positive cubes by the two-square theorem. -/
def H1 : Prop :=
  ∀ n t R : ℕ, 0 < t → R < t^2 →
    (∀ q ∈ R.primeFactors, q % 4 = 3 → Even (padicValNat q R)) →
    n = 4*t^3 + 6*t*R →
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a^3+b^3+c^3+d^3 = n

/-- Only predecessors m which are themselves exceptions need a search.
Try two odd bases a,b. The remaining half-sum k is fixed. Search its
divisors v in a short interval and use a single integer square root. -/
def H2 : Prop :=
  ∀ m ∈ S, 7373170279850 < 8*m → m < 7373170279850 →
    (¬ ∃ t R : ℕ, 0 < t ∧ R < t^2 ∧
      (∀ q ∈ R.primeFactors, q % 4 = 3 → Even (padicValNat q R)) ∧
      8*m = 4*t^3 + 6*t*R) →
    ∃ a b k v : ℕ, a % 2 = 1 ∧ b % 2 = 1 ∧ a ≤ b ∧ a^3+b^3+2*k = 8*m ∧
      v ∣ k ∧ v^3 ≤ k ∧ k < 4*v^3 ∧
      3 * (Nat.sqrt ((k/v - v^2)/3))^2 = k/v - v^2

private theorem parity (x : ℕ) : x^3 % 2 = x % 2 := by
  rw [Nat.pow_mod]
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h]

/-- Write two positive bases of the same parity as v+w and v-w. -/
private theorem centres (c d : ℕ) (hc : 0 < c) (hd : 0 < d)
    (h : c % 2 = d % 2) :
    ∃ v w : ℕ, w < v ∧ c^3+d^3 = 2*(v*(v^2+3*w^2)) := by
  have ordered (x y : ℕ) (hx : 0 < x) (hxy : x ≤ y) (he : x % 2 = y % 2) :
      ∃ v w : ℕ, w < v ∧ x^3+y^3 = 2*(v*(v^2+3*w^2)) := by
    let v := (x+y)/2
    let w := (y-x)/2
    have h₁ : x + w = v := by dsimp [v,w]; omega
    have h₂ : y = x + 2*w := by dsimp [w]; omega
    refine ⟨v,w,by omega,?_⟩
    generalize w = z at h₁ h₂ ⊢
    rw [h₂, ← h₁]
    ring
  rcases le_total c d with hcd|hdc
  · exact ordered c d hc hcd h
  · rw [add_comm (c^3)]
    exact ordered d c hd hdc h.symm

/-- Exact divisor test for the other two bases. The strict upper bound
ensures w < v, hence positivity even when k is a perfect cube. -/
theorem divisor_test (k : ℕ) :
    (∃ c d : ℕ, 0 < c ∧ 0 < d ∧ c^3+d^3 = 2*k) ↔
    ∃ v : ℕ, v ∣ k ∧ v^3 ≤ k ∧ k < 4*v^3 ∧
      3 * (Nat.sqrt ((k/v - v^2)/3))^2 = k/v - v^2 := by
  constructor
  · rintro ⟨c,d,hc,hd,eq⟩
    obtain ⟨v,w,hw,h⟩ := centres c d hc hd (by have := parity c; have := parity d; omega)
    have hv : 0 < v := by omega
    have hsq : w^2 < v^2 := Nat.pow_lt_pow_left hw (by decide)
    have he : k = v*(v^2+3*w^2) := by omega
    rw [he]
    refine ⟨v,dvd_mul_right _ _,?_,?_,?_⟩
    · rw [pow_succ']
      exact Nat.mul_le_mul_left v (by omega)
    · have ht := Nat.mul_lt_mul_of_pos_left (show v^2+3*w^2 < 4*v^2 by omega) hv
      nlinarith only [ht]
    · rw [Nat.mul_div_cancel_left _ hv, Nat.add_sub_cancel_left,
          Nat.mul_div_cancel_left _ (by decide : 0 < 3), Nat.sqrt_eq']
  · rintro ⟨v,hdiv,lo,hi,hs⟩
    have hv : 0 < v := Nat.pos_of_ne_zero (by intro h; subst v; simp at hi)
    have hk : v * (k/v) = k := Nat.mul_div_cancel' hdiv
    have hl : v^2 ≤ k/v := le_of_mul_le_mul_left (by rw [hk, ← pow_succ']; exact lo) hv
    let w := Nat.sqrt ((k/v - v^2)/3)
    have hq : k/v = v^2+3*w^2 := by dsimp [w]; omega
    rw [hq] at hk
    have hw : w < v := by
      by_contra! h
      have ht := Nat.mul_le_mul_left v
        (show 4*v^2 ≤ v^2+3*w^2 by have := Nat.pow_le_pow_left h 2; omega)
      nlinarith only [ht,hi,hk]
    refine ⟨v+w,v-w,by omega,by omega,?_⟩
    have ht : v = (v-w)+w := by omega
    generalize v-w = z at ht ⊢
    rw [← hk, ht]
    ring

/-- If the predecessor is exceptional, all-even bases are impossible.
An even total then supplies two odd bases, which may be placed first. -/
private theorem odd_pair {m : ℕ} (hm : m ∈ S)
    (rep : ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a^3+b^3+c^3+d^3 = 8*m) :
    ∃ a b c d : ℕ, a % 2 = 1 ∧ b % 2 = 1 ∧ a ≤ b ∧
      0 < c ∧ 0 < d ∧ a^3+b^3+c^3+d^3 = 8*m := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,eq⟩ := rep
  have ne : ¬ (2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d) := by
    rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩,⟨z,rfl⟩⟩
    apply hm.2
    refine ⟨u,v,w,z,by omega,by omega,by omega,by omega,?_⟩
    ring_nf at eq
    omega
  suffices h : ∃ x y z t : ℕ, x % 2 = 1 ∧ y % 2 = 1 ∧
      0 < z ∧ 0 < t ∧ x^3+y^3+z^3+t^3 = 8*m by
    obtain ⟨x,y,z,t,hx,hy,hz,ht,e⟩ := h
    rcases le_total x y with l|l
    · exact ⟨x,y,z,t,hx,hy,l,hz,ht,e⟩
    · exact ⟨y,x,z,t,hy,hx,l,hz,ht,by omega⟩
  have pa := parity a
  have pb := parity b
  have pc := parity c
  have pd := parity d
  have pairs : (a%2=1 ∧ b%2=1) ∨ (a%2=1 ∧ c%2=1) ∨ (a%2=1 ∧ d%2=1) ∨
      (b%2=1 ∧ c%2=1) ∨ (b%2=1 ∧ d%2=1) ∨ (c%2=1 ∧ d%2=1) := by omega
  rcases pairs with h|h|h|h|h|h
  · exact ⟨a,b,c,d,h.1,h.2,hc,hd,eq⟩
  · exact ⟨a,c,b,d,h.1,h.2,hb,hd,by omega⟩
  · exact ⟨a,d,b,c,h.1,h.2,hb,hc,by omega⟩
  · exact ⟨b,c,a,d,h.1,h.2,ha,hd,by omega⟩
  · exact ⟨b,d,a,c,h.1,h.2,ha,hc,by omega⟩
  · exact ⟨c,d,a,b,h.1,h.2,ha,hb,by omega⟩

theorem necessary (band : OMA.R_oeis_a057905_R1_H2_R1.H2) : H2 := by
  intro m hm lo hi _
  obtain ⟨a,b,c,d,ha,hb,hab,hc,hd,e⟩ :=
    odd_pair hm (band (8*m) lo (by omega) (dvd_mul_right _ _))
  have pa := parity a
  have pb := parity b
  let k := (c^3+d^3)/2
  have hk : c^3+d^3 = 2*k := by dsimp [k]; omega
  obtain ⟨v,hv⟩ := (divisor_test k).mp ⟨c,d,hc,hd,hk⟩
  exact ⟨a,b,k,v,ha,hb,hab,by omega,hv⟩

/-- Scaling the predecessor cannot handle the upper endpoint. -/
theorem endpoint :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a^3+b^3+c^3+d^3 = 8*7373170279850 :=
  ⟨4,1591,13876,38329,by decide,by decide,by decide,by decide,by decide⟩

theorem main : H1 → H2 → OMA.R_oeis_a057905_R1_H2_R1.H2 := by
  intro disk search n lo hi hdiv
  obtain ⟨m,rfl⟩ := hdiv
  by_cases he : m = 7373170279850
  · subst m
    exact endpoint
  by_cases h : ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a^3+b^3+c^3+d^3 = m
  · exact OMA.R_oeis_a057905_R1_H2_R1.scale_representation h
  by_cases easy : ∃ t R : ℕ, 0 < t ∧ R < t^2 ∧
      (∀ q ∈ R.primeFactors, q % 4 = 3 → Even (padicValNat q R)) ∧
      8*m = 4*t^3 + 6*t*R
  · obtain ⟨t,R,ht,hr,hf,eq⟩ := easy
    exact disk _ t R ht hr hf eq
  obtain ⟨a,b,k,v,ha,hb,_,eq,hv⟩ := search m ⟨by omega,h⟩ lo (by omega) easy
  obtain ⟨c,d,hc,hd,hk⟩ := (divisor_test k).mpr ⟨v,hv⟩
  exact ⟨a,b,c,d,by omega,by omega,hc,hd,by omega⟩

theorem band_iff_search (disk : H1) : OMA.R_oeis_a057905_R1_H2_R1.H2 ↔ H2 :=
  ⟨necessary, main disk⟩

end OMA.R_oeis_a057905_R1_H2_R1_H2_R1
