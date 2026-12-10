import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
Every residue is a sum of four positive cubes. The prime case uses
Cauchy–Davenport. We lift in one coordinate, starting modulo 9 at 3,
and combine the four coordinates separately by the Chinese remainder theorem.
This explains a limitation of testing the proposed last exception in A057905.
-/

namespace CubeLocal
open Finset
open scoped Pointwise

-- Two distinct cube roots determine the only possible third root.
private theorem third_root {K : Type} [Field K] {a b x : K}
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (ha : a^3 = x^3) (hb : b^3 = x^3) : x = -(a+b) := by
  have quad (t : K) (h : x ≠ t) (he : t^3 = x^3) :
      x^2 + x*t + t^2 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr h)
    calc
      (x-t)*(x^2+x*t+t^2) = x^3-t^3 := by ring
      _ = 0 := sub_eq_zero.mpr he.symm
  have hz : (a-b)*(x+(a+b)) = 0 := by
    calc
      _ = (x^2+x*a+a^2) - (x^2+x*b+b^2) := by ring
      _ = 0 := by rw [quad a hxa ha, quad b hxb hb, sub_self]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab))

private theorem cube_fiber {K : Type} [Field K] [DecidableEq K] (s : Finset K) (v : K)
    (hs : ∀ x ∈ s, x^3 = v) : s.card ≤ 3 := by
  by_cases h : 1 < s.card
  · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h
    have sub : s ⊆ {a,b,-(a+b)} := by
      intro x hx
      simp only [mem_insert, mem_singleton]
      by_cases hxa : x = a
      · exact .inl hxa
      by_cases hxb : x = b
      · exact .inr (.inl hxb)
      exact .inr (.inr (third_root hab hxa hxb
        ((hs a ha).trans (hs x hx).symm) ((hs b hb).trans (hs x hx).symm)))
    exact (card_le_card sub).trans card_le_three
  · omega

-- The zero fiber contributes exactly one. This saves the two units
-- lost when applying Cauchy–Davenport twice.
private theorem cube_count (p : ℕ) [Fact p.Prime] :
    p + 2 ≤ 3 * (univ.image (fun x : ZMod p => x^3)).card := by
  let s := univ.image (fun x : ZMod p => x^3)
  let f := fun y : ZMod p => (univ.filter (fun x : ZMod p => x^3 = y)).card
  have h0 : (0 : ZMod p) ∈ s := mem_image.mpr ⟨0, mem_univ _, by simp⟩
  have hz : f 0 = 1 := by
    have he : (univ.filter (fun x : ZMod p => x^3 = 0)) = {0} := by
      ext x
      simp
    unfold f
    rw [he, card_singleton]
  have bound : ∀ y, f y ≤ 3 := fun y =>
    cube_fiber _ y (fun _ hx => (mem_filter.mp hx).2)
  have count : p = ∑ y ∈ s, f y := by
    simpa only [card_univ, ZMod.card] using
      (card_eq_sum_card_image (fun x : ZMod p => x^3) univ)
  have small : (∑ y ∈ s.erase 0, f y) ≤ (s.card-1)*3 := by
    calc
      _ ≤ ∑ _y ∈ s.erase 0, 3 := sum_le_sum (fun y _ => bound y)
      _ = _ := by simp [card_erase_of_mem h0]
  rw [← sum_erase_add _ _ h0, hz] at count
  have := card_pos.mpr (show s.Nonempty from ⟨0, h0⟩)
  change p + 2 ≤ 3 * s.card
  omega

theorem prime_start (p n : ℕ) (hp : p.Prime) :
    ∃ a b c : ℕ, (1 + a^3 + b^3 + c^3) ≡ n [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  let s := univ.image (fun x : ZMod p => x^3)
  have hs : s.Nonempty := ⟨0, mem_image.mpr ⟨0, mem_univ _, by simp⟩⟩
  have full : s+s+s = univ := by
    apply eq_univ_of_card
    apply le_antisymm (card_le_univ _)
    rw [ZMod.card]
    have hc : p+2 ≤ 3*s.card := cube_count p
    have h₁ := ZMod.cauchy_davenport hp hs hs
    have h₂ := ZMod.cauchy_davenport hp (hs.add hs) hs
    have := card_pos.mpr hs
    omega
  have hit : (n : ZMod p)-1 ∈ s+s+s := by rw [full]; exact mem_univ _
  obtain ⟨w, hw, z, hz, hsum⟩ := mem_add.mp hit
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hw
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := mem_image.mp hy
  obtain ⟨c, _, rfl⟩ := mem_image.mp hz
  refine ⟨a.val, b.val, c.val, (ZMod.natCast_eq_natCast_iff _ _ p).mp ?_⟩
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, ZMod.natCast_zmod_val]
  calc
    _ = (a^3+b^3+c^3)+1 := by ring
    _ = n := by rw [hsum, sub_add_cancel]

end CubeLocal

namespace CubeLocal

/-- Change the next base-p digit using any coefficient coprime to p. -/
private theorem nextDigit {m p r s n : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hr : p.Coprime r) (hs : s ≡ n [MOD m]) :
    ∃ t : ℕ, s + m * (r * t) ≡ n [MOD m*p] := by
  -- Choose a representative of n at least s, so subtraction stays in ℕ.
  have high : s ≤ n + m*p*s := by
    have h := Nat.le_mul_of_pos_left s (Nat.mul_pos hm hp)
    omega
  have same : n + m*p*s ≡ n [MOD m*p] := Nat.add_modulus_mul_modEq_iff.mpr .rfl
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_exists_eq_add high).mp
    (hs.trans (same.of_dvd (dvd_mul_right m p)).symm)
  obtain ⟨v, hv, hz⟩ := Nat.chineseRemainder hr u 0
  obtain ⟨t, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hz
  exact ⟨t, ((hv.mul_left' m).add_left s).trans (hu ▸ same)⟩

/-- Write 3 = q*r with q the part dividing p. At precision q*p*u,
changing x by p*u*t changes only the required digit modulo q*p*u*p.
The invariant x² ≡ 1 modulo p makes its coefficient r. -/
private theorem liftDigit {p q r u x s n : ℕ} (hp : 0 < p) (hu : 0 < u)
    (hq : q ∣ p) (hqr : q*r = 3) (hr : p.Coprime r)
    (hx : x^2 ≡ 1 [MOD p]) (hs : x^3 + s ≡ n [MOD q*(p*u)]) :
    ∃ y : ℕ, y^2 ≡ 1 [MOD p] ∧ y^3 + s ≡ n [MOD q*(p*u)*p] := by
  have hqpos := Nat.pos_of_dvd_of_pos hq hp
  obtain ⟨t, ht⟩ := nextDigit (Nat.mul_pos hqpos (Nat.mul_pos hp hu)) hp hr hs
  refine ⟨x + p*u*t, ?_, ?_⟩
  · have h : x + p*u*t ≡ x [MOD p] := by
      rw [mul_assoc]
      exact Nat.add_modulus_mul_modEq_iff.mpr .rfl
    exact (h.pow 2).trans hx
  obtain ⟨v, hv⟩ := hq
  have digit : x^2 * (r*t) ≡ r*t [MOD p] := by
    simpa only [one_mul] using hx.mul_right (r*t)
  have expand : (x + p*u*t)^3 + s =
      x^3 + s + q*(p*u)*(x^2*(r*t)) + q*(p*u)*p*(r*x*u*t^2 + v*u^2*t^3) := by
    calc
      _ = x^3 + s + q*r*x^2*p*u*t + q*r*x*p^2*u^2*t^2 + p^3*u^3*t^3 := by
        rw [hqr]
        ring
      _ = _ := by rw [hv]; ring
  rw [expand, Nat.add_modulus_mul_modEq_iff]
  exact ((digit.mul_left' (q*(p*u))).add_left (x^3 + s)).trans ht

private theorem liftPowers {p q r x s n : ℕ} (hp : 0 < p)
    (hq : q ∣ p) (hqr : q*r = 3) (hr : p.Coprime r)
    (hx : x^2 ≡ 1 [MOD p]) (hs : x^3 + s ≡ n [MOD q*p]) (k : ℕ) :
    ∃ y : ℕ, y^3 + s ≡ n [MOD p^k] := by
  have step : ∃ y : ℕ, y^2 ≡ 1 [MOD p] ∧ y^3 + s ≡ n [MOD q*(p*p^k)] := by
    induction k with
    | zero => exact ⟨x, hx, by simpa only [pow_zero, mul_one] using hs⟩
    | succ j ih =>
      obtain ⟨y, hy, he⟩ := ih
      rw [pow_succ, ← mul_assoc p, ← mul_assoc q]
      exact liftDigit hp (pow_pos hp j) hq hqr hr hy he
  obtain ⟨y, _, hy⟩ := step
  exact ⟨y, hy.of_dvd ((dvd_mul_left _ p).trans (dvd_mul_left _ q))⟩

theorem power_start (p k n : ℕ) (hp : p.Prime)
    (base : p ≠ 3 → ∃ a b c : ℕ, (1 + a^3 + b^3 + c^3) ≡ n [MOD p]) :
    ∃ a b c d : ℕ, (a^3+b^3+c^3+d^3) ≡ n [MOD p^k] := by
  by_cases h : p = 3
  · subst p
    have small : ∀ i : Fin 9, ∃ a b c d : Fin 3, a.val^2 ≡ 1 [MOD 3] ∧
        a.val^3 + (b.val^3 + c.val^3 + d.val^3) ≡ i.val [MOD 9] := by decide +kernel
    obtain ⟨a,b,c,d,ha,he⟩ := small ⟨n % 9, Nat.mod_lt _ (by decide)⟩
    obtain ⟨y, hy⟩ := liftPowers (q := 3) (r := 1) hp.pos (dvd_refl 3) rfl
      (by decide) ha (he.trans (Nat.mod_modEq n 9)) k
    exact ⟨y,b.val,c.val,d.val,by simpa only [add_assoc] using hy⟩
  · obtain ⟨b,c,d,he⟩ := base h
    have hr := (Nat.coprime_primes hp Nat.prime_three).mpr h
    have seed : 1^3 + (b^3+c^3+d^3) ≡ n [MOD 1*p] := by
      simpa only [one_mul, one_pow, add_assoc] using he
    obtain ⟨y, hy⟩ := liftPowers (q := 1) (r := 3) hp.pos (one_dvd p) rfl hr
      (show 1^2 ≡ 1 [MOD p] from .rfl) seed k
    exact ⟨y,b,c,d,by simpa only [add_assoc] using hy⟩

end CubeLocal

namespace CubeLocal

private theorem sum_congr {m a b c d w x y z : ℕ}
    (ha : a ≡ w [MOD m]) (hb : b ≡ x [MOD m])
    (hc : c ≡ y [MOD m]) (hd : d ≡ z [MOD m]) :
    a^3+b^3+c^3+d^3 ≡ w^3+x^3+y^3+z^3 [MOD m] :=
  (((ha.pow 3).add (hb.pow 3)).add (hc.pow 3)).add (hd.pow 3)

private theorem positive_rep (m a : ℕ) (hm : 0 < m) :
    ∃ x, 0 < x ∧ x ≤ m ∧ x ≡ a [MOD m] := by
  by_cases h : a % m = 0
  · exact ⟨m, hm, le_rfl, by simp [Nat.ModEq, h]⟩
  exact ⟨a % m, Nat.pos_of_ne_zero h, (Nat.mod_lt _ hm).le, by simp [Nat.ModEq]⟩

theorem crt (n : ℕ)
    (powers : ∀ p k : ℕ, p.Prime → ∃ a b c d : ℕ, a^3+b^3+c^3+d^3 ≡ n [MOD p^k])
    (m : ℕ) (hm : 0 < m) :
    ∃ a b c d : ℕ, 0 < a ∧ a ≤ m ∧ 0 < b ∧ b ≤ m ∧
      0 < c ∧ c ≤ m ∧ 0 < d ∧ d ≤ m ∧ a^3+b^3+c^3+d^3 ≡ n [MOD m] := by
  have all : ∀ t : ℕ, 0 < t → ∃ a b c d : ℕ, a^3+b^3+c^3+d^3 ≡ n [MOD t] := by
    apply Nat.recOnPrimeCoprime
    · intro h
      exact absurd h (lt_irrefl _)
    · exact fun p k hp _ => powers p k hp
    · intro r s hr hs co left right _
      obtain ⟨a,b,c,d,hl⟩ := left (by omega)
      obtain ⟨w,x,y,z,hr'⟩ := right (by omega)
      obtain ⟨A,ha,hw⟩ := Nat.chineseRemainder co a w
      obtain ⟨B,hb,hx⟩ := Nat.chineseRemainder co b x
      obtain ⟨C,hc,hy⟩ := Nat.chineseRemainder co c y
      obtain ⟨D,hd,hz⟩ := Nat.chineseRemainder co d z
      exact ⟨A,B,C,D,(Nat.modEq_and_modEq_iff_modEq_mul co).mp
        ⟨(sum_congr ha hb hc hd).trans hl, (sum_congr hw hx hy hz).trans hr'⟩⟩
  obtain ⟨a,b,c,d,h⟩ := all m hm
  obtain ⟨A,pa,ua,ha⟩ := positive_rep m a hm
  obtain ⟨B,pb,ub,hb⟩ := positive_rep m b hm
  obtain ⟨C,pc,uc,hc⟩ := positive_rep m c hm
  obtain ⟨D,pd,ud,hd⟩ := positive_rep m d hm
  exact ⟨A,B,C,D,pa,ua,pb,ub,pc,uc,pd,ud,(sum_congr ha hb hc hd).trans h⟩

end CubeLocal

namespace CubeLocal

/-- Every residue has representatives with all four bases in [1,m]. -/
theorem positive_cubes_mod (m n : ℕ) (hm : 0 < m) :
    ∃ a b c d : ℕ, 0 < a ∧ a ≤ m ∧ 0 < b ∧ b ≤ m ∧
      0 < c ∧ c ≤ m ∧ 0 < d ∧ d ≤ m ∧ a^3+b^3+c^3+d^3 ≡ n [MOD m] :=
  crt n (fun p k hp => power_start p k n hp (fun _ => prime_start p n hp)) m hm

/-- Even a finite family of congruences has a simultaneous solution
when no upper bound on the bases is imposed. -/
theorem simultaneous (s : Finset ℕ) (hs : ∀ m ∈ s, 0 < m) (n : ℕ) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      ∀ m ∈ s, a^3+b^3+c^3+d^3 ≡ n [MOD m] := by
  obtain ⟨a,b,c,d,ha,_,hb,_,hc,_,hd,_,h⟩ :=
    positive_cubes_mod (∏ m ∈ s, m) n (Finset.prod_pos hs)
  exact ⟨a,b,c,d,ha,hb,hc,hd,fun m hm => h.of_dvd
    (Finset.dvd_prod_of_mem (fun i : ℕ => i) hm)⟩

/-- Small moduli admit a false positive at the proposed last exception,
even under the bound on the whole sum. -/
theorem bounded_false_positive (m : ℕ) (hm : 0 < m) (hu : m ≤ 12261) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a^3+b^3+c^3+d^3 < 7373170279850 ∧
      a^3+b^3+c^3+d^3 ≡ 7373170279850 [MOD m] := by
  obtain ⟨a,b,c,d,ha,ua,hb,ub,hc,uc,hd,ud,h⟩ := positive_cubes_mod m 7373170279850 hm
  refine ⟨a,b,c,d,ha,hb,hc,hd,?_,h⟩
  have bound (x : ℕ) (hx : x ≤ m) : x^3 ≤ 12261^3 :=
    Nat.pow_le_pow_left (hx.trans hu) 3
  exact lt_of_le_of_lt
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bound a ua) (bound b ub))
      (bound c uc)) (bound d ud)) (by decide)

end CubeLocal
