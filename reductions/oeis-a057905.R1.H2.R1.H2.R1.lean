import OMAReductions.R_oeis_a057905_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime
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

private theorem odd_cube_mod_eight {x : ℕ} (hx : x % 2 = 1) : x^3 % 8 = x % 8 := by
  have h : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h | h | h <;> rw [h]

private theorem mixed_pair_sum {a b t r : ℕ} (ha : a+r = 4*t) (hb : b = 4*t+r) :
    a^3+b^3 = 8*(16*t^3 + 3*t*r^2) := by
  calc
    a^3+b^3 = 2*(4*t)^3 + 6*(4*t)*r^2 := by rw [hb, ← ha]; ring
    _ = _ := by ring

/-- Exactly two odd bases give a cubic equation at the predecessor.
Their sum must be a multiple of eight, so they are symmetric about
4t with odd displacement r. -/
theorem mixed_pair_iff (m : ℕ) :
    (∃ a b c d : ℕ, a % 2 = 1 ∧ b % 2 = 1 ∧ a ≤ b ∧
      0 < c ∧ 0 < d ∧ c % 2 = 0 ∧ d % 2 = 0 ∧ a^3+b^3+c^3+d^3 = 8*m) ↔
    ∃ t r u v : ℕ, r % 2 = 1 ∧ r < 4*t ∧ 0 < u ∧ 0 < v ∧
      m = 16*t^3 + 3*t*r^2 + u^3 + v^3 := by
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hab,hc,hd,pc,pd,e⟩
    obtain ⟨u,rfl⟩ := Nat.dvd_of_mod_eq_zero pc
    obtain ⟨v,rfl⟩ := Nat.dvd_of_mod_eq_zero pd
    have h : a^3+b^3+8*u^3+8*v^3 = 8*m := by
      simpa only [mul_pow, show 2^3 = (8 : ℕ) by decide] using e
    have pa := odd_cube_mod_eight ha
    have pb := odd_cube_mod_eight hb
    let t := (a+b)/8
    let r := (b-a)/2
    have ht : 4*t = a+r := by dsimp [t,r]; omega
    have hr : b = a+2*r := by dsimp [r]; omega
    refine ⟨t,r,u,v,by omega,by omega,by omega,by omega,?_⟩
    rw [mixed_pair_sum ht.symm (by omega : b = 4*t+r)] at h
    rw [← mul_add, ← mul_add] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) h.symm
  · rintro ⟨t,r,u,v,hr,ht,hu,hv,rfl⟩
    refine ⟨4*t-r,4*t+r,2*u,2*v,by omega,by omega,by omega,
      by omega,by omega,by omega,by omega,?_⟩
    rw [mixed_pair_sum (show 4*t-r+r = 4*t by omega) rfl]
    ring

private theorem sort_odd {a b c d : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hc : c % 2 = 1) (hd : d % 2 = 1) (hab : a ≤ b) :
    ∃ w x y z : ℕ, w % 2 = 1 ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 ∧
      w ≤ x ∧ x ≤ y ∧ y ≤ z ∧ w^3+x^3+y^3+z^3 = a^3+b^3+c^3+d^3 := by
  wlog hcd : c ≤ d generalizing c d
  · rw [add_right_comm (_ + _)]
    exact this hd hc (by omega)
  wlog hac : a ≤ c generalizing a b c d
  · rw [add_assoc (_ + _), add_comm (a^3 + _), ← add_assoc]
    apply this (a := c) (b := d) (c := a) (d := b) <;> omega
  rcases le_total b c with h|h
  · exact ⟨a,b,c,d,ha,hb,hc,hd,hab,h,hcd,rfl⟩
  rcases le_total b d with h'|h'
  · exact ⟨a,c,b,d,ha,hc,hb,hd,hac,h,h',by omega⟩
  · exact ⟨a,c,d,b,ha,hc,hd,hb,hac,hcd,h',by omega⟩

/-- The positive search for 8m reduces to a test at m and, only where
that test fails, sorted odd quadruples with sum divisible by eight. -/
theorem search_iff_four_odd :
    H2 ↔ ∀ m ∈ S, 7373170279850 < 8*m → m < 7373170279850 →
      (¬ ∃ t R : ℕ, 0 < t ∧ R < t^2 ∧
        (∀ q ∈ R.primeFactors, q % 4 = 3 → Even (padicValNat q R)) ∧
        8*m = 4*t^3 + 6*t*R) →
      (¬ ∃ t r u v : ℕ, r % 2 = 1 ∧ r < 4*t ∧ 0 < u ∧ 0 < v ∧
        m = 16*t^3 + 3*t*r^2 + u^3 + v^3) →
      ∃ a b c d : ℕ, a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 1 ∧
        a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ 8 ∣ a+b+c+d ∧ a^3+b^3+c^3+d^3 = 8*m := by
  constructor
  · intro search m hm lo hi disk mixed
    obtain ⟨a,b,k,v,ha,hb,hab,eq,hv⟩ := search m hm lo hi disk
    obtain ⟨c,d,hc,hd,hk⟩ := (divisor_test k).mpr ⟨v,hv⟩
    have pc := parity c
    have pd := parity d
    have ne : ¬(c % 2 = 0 ∧ d % 2 = 0) :=
      fun h => mixed ((mixed_pair_iff m).mp ⟨a,b,c,d,ha,hb,hab,hc,hd,h.1,h.2,by omega⟩)
    obtain ⟨w,x,y,z,hw,hx,hy,hz,o,p,q,e⟩ :=
      sort_odd ha hb (by omega : c % 2 = 1) (by omega : d % 2 = 1) hab
    refine ⟨w,x,y,z,hw,hx,hy,hz,o,p,q,?_,by omega⟩
    have := odd_cube_mod_eight hw
    have := odd_cube_mod_eight hx
    have := odd_cube_mod_eight hy
    have := odd_cube_mod_eight hz
    omega
  · intro rest m hm lo hi disk
    suffices h : ∃ a b c d : ℕ, a % 2 = 1 ∧ b % 2 = 1 ∧ a ≤ b ∧
        0 < c ∧ 0 < d ∧ a^3+b^3+c^3+d^3 = 8*m by
      obtain ⟨a,b,c,d,ha,hb,hab,hc,hd,e⟩ := h
      have := parity a
      have := parity b
      let k := (c^3+d^3)/2
      have hk : c^3+d^3 = 2*k := by dsimp [k]; omega
      obtain ⟨v,hv⟩ := (divisor_test k).mp ⟨c,d,hc,hd,hk⟩
      exact ⟨a,b,k,v,ha,hb,hab,by omega,hv⟩
    by_cases h : ∃ t r u v : ℕ, r % 2 = 1 ∧ r < 4*t ∧ 0 < u ∧ 0 < v ∧
        m = 16*t^3 + 3*t*r^2 + u^3 + v^3
    · obtain ⟨a,b,c,d,ha,hb,hab,hc,hd,_,_,e⟩ := (mixed_pair_iff m).mpr h
      exact ⟨a,b,c,d,ha,hb,hab,hc,hd,e⟩
    obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,_,_,_,e⟩ := rest m hm lo hi disk h
    exact ⟨a,b,c,d,ha,hb,hab,by omega,by omega,e⟩

private theorem mixed_of_rows {m : ℕ} {rows : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (ok : ∀ z ∈ rows, let (k,t,r,u,v) := z
      r % 2 = 1 ∧ r < 4*t ∧ 0 < u ∧ 0 < v ∧ k = 16*t^3 + 3*t*r^2 + u^3 + v^3)
    (h : m ∈ rows.map Prod.fst) :
    ∃ t r u v : ℕ, r % 2 = 1 ∧ r < 4*t ∧ 0 < u ∧ 0 < v ∧
      m = 16*t^3 + 3*t*r^2 + u^3 + v^3 := by
  obtain ⟨⟨k,t,r,u,v⟩,hz,rfl⟩ := List.mem_map.mp h
  exact ⟨t,r,u,v,ok _ hz⟩

/-- The mixed case covers all entries of Table 11 and the two further
entries of Table 15 with N < 8m ≤ 8N in Deshouillers, Hennecart and
Landreau, Math. Comp. 69 (2000), doi:10.1090/S0025-5718-99-01116-3.
The tables only select inputs. No completeness or exception claim
from the computation with nonnegative cubes is assumed here. -/
theorem mixed_examples (m : ℕ)
    (h : m ∈ ([
      (936140172206, 2254, 7923, 3887, 6461),
      (1427500392170, 4102, 1029, 5327, 5417),
      (3802208355158, 6127, 1791, 596, 3977),
      (3825977414234, 2935, 9645, 9725, 11894),
      (3870821254730, 2206, 5067, 2588, 15200),
      (3889185641834, 5209, 5457, 3992, 10319),
      (4058748783302, 1228, 1851, 4859, 15743),
      (4075773601316, 4813, 5463, 3629, 12194),
      (4086898600082, 4198, 4689, 9203, 12269),
      (4097950646674, 6182, 3339, 2926, 4414),
      (4101746020978, 3755, 14373, 2068, 9721),
      (4145452151270, 3250, 6747, 5084, 14456),
      (4176071432950, 3683, 10011, 9373, 11308),
      (4243508161924, 2564, 1707, 1030, 15808),
      (4258171417378, 4931, 8925, 2488, 10465),
      (4260747448381, 3527, 14007, 4186, 11212),
      (4261453542490, 3995, 6243, 8497, 12928),
      (4335278405602, 3911, 8013, 4384, 13645),
      (4351566387514, 2678, 6795, 2020, 15418),
      (4364287298060, 1405, 3753, 5645, 15980),
      (4455736568986, 5477, 6471, 6139, 9682),
      (4592346735722, 5998, 4305, 4550, 8930),
      (4626872001454, 6287, 111, 250, 8665),
      (4639786626164, 5794, 939, 2453, 11441),
      (4662046058890, 4127, 12591, 5644, 11173),
      (4668204750962, 5062, 11145, 5096, 8312),
      (4798029384914, 6085, 7869, 1019, 3950),
      (4798065694586, 5329, 5391, 6512, 11783),
      (4799676641980, 1124, 1101, 2326, 16822),
      (4960851010042, 6599, 2289, 5005, 5116),
      (4986551506702, 3434, 9819, 100, 14956),
      (5041706085742, 5231, 11793, 1042, 8281),
      (5263158954910, 4835, 9189, 7504, 12181),
      (5269052852662, 2978, 4389, 8008, 16084),
      (5284099948018, 3761, 10227, 4039, 14716),
      (5368106543558, 4666, 15297, 4118, 7352),
      (5521284141881, 571, 1515, 2306, 17654),
      (5676158919722, 5326, 12639, 3440, 8732),
      (6021018973490, 2914, 2631, 7337, 17291),
      (6196484961230, 2176, 7221, 7481, 17405),
      (6496802093380, 584, 1941, 14437, 15151),
      (7373170279850, 5239, 11895, 1013, 14174)
    ] : List (ℕ × ℕ × ℕ × ℕ × ℕ)).map Prod.fst) :
    ∃ t r u v : ℕ, r % 2 = 1 ∧ r < 4*t ∧ 0 < u ∧ 0 < v ∧
      m = 16*t^3 + 3*t*r^2 + u^3 + v^3 := by
  refine mixed_of_rows ?_ h
  decide

set_option maxRecDepth 4096 in
/-- The mixed construction can genuinely reach beyond the common-centre
test. For this input even the equation and radius bound are incompatible.
Indeed, 4m has no divisor between 9 and 24999. -/
theorem mixed_beyond_disk :
    (∃ t r u v : ℕ, r % 2 = 1 ∧ r < 4*t ∧ 0 < u ∧ 0 < v ∧
      4058748783302 = 16*t^3 + 3*t*r^2 + u^3 + v^3) ∧
    ¬ ∃ t R : ℕ, 0 < t ∧ R < t^2 ∧ 8*4058748783302 = 4*t^3 + 6*t*R := by
  refine ⟨mixed_examples _ (by decide), ?_⟩
  rintro ⟨t,R,ht,hr,eq⟩
  have lo : 8 < t := by
    by_contra! h
    have hu : R ≤ 8^2 := hr.le.trans (Nat.pow_le_pow_left h 2)
    have := Nat.pow_le_pow_left h 3
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 6 h) hu
    omega
  have hi : t < 25000 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  have div : t ∣ 8*1079059*1880689 := by
    refine ⟨2*t^2+3*R, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_⟩
    calc
      2*(8*1079059*1880689) = 8*4058748783302 := by decide
      _ = _ := by rw [eq]; ring
  have cp {p : ℕ} (hp : p.Prime) (hl : 25000 ≤ p) : t.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht (hi.trans_le hl))).symm
  have p : Nat.Prime 1079059 := by norm_num
  have q : Nat.Prime 1880689 := by norm_num
  have h := (cp q (by decide)).dvd_of_dvd_mul_right div
  exact Nat.not_dvd_of_pos_of_lt (by decide) lo ((cp p (by decide)).dvd_of_dvd_mul_right h)

private theorem four_odd_identity {a b c d t h p q r s : ℕ}
    (ha : a+r=p) (hb : b=p+r) (hc : c+s=q) (hd : d=q+s)
    (hp : p+h=2*t) (hq : q=2*t+h) :
    a^3+b^3+c^3+d^3 = 2*(16*t^3+12*t*h^2+3*p*r^2+3*q*s^2) := by
  have pair {x y z u : ℕ} (hx : x+u=z) (hy : y=z+u) :
      x^3+y^3 = 2*z^3+6*z*u^2 := by rw [hy,← hx]; ring
  have centre : p^3+q^3 = 16*t^3+12*t*h^2 := by
    rw [pair hp hq]
    ring
  rw [add_assoc (_ + _), pair ha hb, pair hc hd, ← centre]
  ring

/-- For the all-odd branch, search t, h, r only. The ordered pairs
have centres p = 2t-h and q = 2t+h. The sum of cubes then fixes the
square of the second displacement s. The last equality checks exact
division and the square root, and r+s ≤ 2h keeps the pairs ordered. -/
theorem four_odd_iff_sqrt (m : ℕ) :
    (∃ a b c d : ℕ, a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 1 ∧
      a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ 8 ∣ a+b+c+d ∧ a^3+b^3+c^3+d^3 = 8*m) ↔
    ∃ t h r : ℕ, 4*t^3 ≤ m ∧ t % 3 = m % 3 ∧ 0 < h ∧ h < 2*t ∧
      let p := 2*t-h
      let q := 2*t+h
      let k := 16*t^3+12*t*h^2+3*p*r^2
      let s := Nat.sqrt ((4*m-k)/(3*q))
      r < p ∧ r+s ≤ 2*h ∧ (p+r) % 2 = 1 ∧ (q+s) % 2 = 1 ∧ 4*m = k+3*q*s^2 := by
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,hab,hbc,hcd,⟨t,ht⟩,e⟩
    let h := 2*t - (a+b)/2
    let r := (b-a)/2
    let s := (d-c)/2
    let p := 2*t-h
    let q := 2*t+h
    have hp : p+h = 2*t := by dsimp [p,h]; omega
    have A : a+r=p := by dsimp [p,h,r]; omega
    have B : b=p+r := by dsimp [p,h,r]; omega
    have C : c+s=q := by dsimp [q,h,s]; omega
    have D : d=q+s := by dsimp [q,h,s]; omega
    rw [four_odd_identity A B C D hp (show q=2*t+h from rfl)] at e
    have E : 4*m = 16*t^3+12*t*h^2+3*p*r^2+3*q*s^2 := by omega
    have mod3 : t % 3 = m % 3 := by
      have ht3 : t^3 % 3 = t % 3 := by
        rw [Nat.pow_mod]
        rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with u|u|u <;> rw [u]
      rw [mul_assoc 12, mul_assoc 3 p, mul_assoc 3 q] at E
      omega
    refine ⟨t,h,r,by omega,mod3,by omega,by omega,?_⟩
    let k := 16*t^3+12*t*h^2+3*p*r^2
    let z := Nat.sqrt ((4*m-k)/(3*q))
    have ez : z = s := by
      dsimp [z,k]
      rw [E, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega : 0 < 3*q),
        Nat.sqrt_eq']
    change r < p ∧ r+z ≤ 2*h ∧ (p+r) % 2 = 1 ∧ (q+z) % 2 = 1 ∧ 4*m = k+3*q*z^2
    rw [ez]
    exact ⟨by omega,by omega,by omega,by omega,E⟩
  · rintro ⟨t,h,r,_,_,hpos,hh,hs⟩
    let p := 2*t-h
    let q := 2*t+h
    let k := 16*t^3+12*t*h^2+3*p*r^2
    let s := Nat.sqrt ((4*m-k)/(3*q))
    change r < p ∧ r+s ≤ 2*h ∧ (p+r) % 2 = 1 ∧ (q+s) % 2 = 1 ∧ 4*m = k+3*q*s^2 at hs
    obtain ⟨hr,hord,ha,hd,E⟩ := hs
    have hp : p+h=2*t := by dsimp [p]; omega
    have hq : q=2*t+h := rfl
    refine ⟨p-r,p+r,q-s,q+s,by omega,ha,by omega,hd,by omega,by omega,
      by omega,⟨t,by omega⟩,?_⟩
    rw [four_odd_identity (show p-r+r=p by omega) rfl (show q-s+s=q by omega) rfl hp hq]
    unfold k at E
    omega

end OMA.R_oeis_a057905_R1_H2_R1_H2_R1
