import PointOrder
import Scalar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Reduction of the integer ladder modulo every prime divisor.

No group structure modulo the candidate n is assumed. For a prime divisor p,
the invariant is conditional on Z being nonzero modulo p. Since every update
multiplies Z, invertibility at the end certifies every earlier denominator.
-/
namespace PrimeStep

open WeierstrassCurve

set_option maxHeartbeats 2400000
noncomputable section

variable {p n : ℕ} [Fact p.Prime]

def short (a b : ZMod p) : Affine (ZMod p) := ⟨0,0,0,a,b⟩

def Represents {a b : ZMod p} (Q : (short a b).Point) (T : Triple) : Prop :=
  (T.Z : ZMod p) ≠ 0 →
    ∃ x y, ∃ h : (short a b).Nonsingular x y,
      Q = .some x y h ∧ (T.X : ZMod p) = x * T.Z^2 ∧ (T.Y : ZMod p) = y * T.Z^3

lemma castRem (div : p ∣ n) (x : ℕ) : ((x % n : ℕ) : ZMod p) = (x : ZMod p) := by
  have he := congrArg (fun u : ℕ => (u : ZMod p)) (Nat.mod_add_div x n)
  simpa only [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff n p).mpr div,
    zero_mul, add_zero] using he

lemma castDiff (pos : 0 < n) (div : p ∣ n) (u v : ℕ) :
    ((diff n u v : ℕ) : ZMod p) = (u : ZMod p) - v := by
  have le : v % n ≤ u + n := (Nat.mod_lt v pos).le.trans (Nat.le_add_left n u)
  rw [diff, castRem div, Nat.cast_sub le, Nat.cast_add, castRem div,
    (ZMod.natCast_eq_zero_iff n p).mpr div, add_zero]

private theorem step {a b : ZMod p} (pos : 0 < n) (div : p ∣ n)
    (T : Triple) (u m c : ℕ) {x y x' y' : ZMod p}
    (h : (short a b).Nonsingular x y) (h' : (short a b).Nonsingular x' y')
    (hx : (T.X : ZMod p) = x * T.Z^2) (hy : (T.Y : ZMod p) = y * T.Z^3)
    (hu : (u : ZMod p) = x' * T.Z^2)
    (hxy : ¬ (x = x' ∧ y = (short a b).negY x' y'))
    (hm : (m : ZMod p) = (short a b).slope x x' y y' * c * T.Z) :
    Represents (Affine.Point.some x y h + Affine.Point.some x' y' h') (advance n T u m c) := by
  intro _
  rw [Affine.Point.add_some hxy]
  refine ⟨_, _, _, rfl, ?_, ?_⟩ <;>
    simp only [advance, castDiff pos div, castRem div, Nat.cast_mul, Nat.cast_add,
      hx, hy, hu, hm, Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, short] <;> ring

lemma twice_ok {a : ℕ} {b : ZMod p} {Q : (short (a : ZMod p) b).Point} {T : Triple}
    (pos : 0 < n) (div : p ∣ n) (rep : Represents Q T) :
    Represents (Q + Q) (twice n a T) := by
  intro hz
  have nz : (2 * (T.Y : ZMod p)) * T.Z ≠ 0 := by
    simpa only [twice, advance, castRem div, Nat.cast_mul, Nat.cast_ofNat] using hz
  obtain ⟨x,y,h,eq,hx,hy⟩ := rep (right_ne_zero_of_mul nz)
  have h2 : 2 * y ≠ 0 := by
    rw [hy, ← mul_assoc] at nz
    exact left_ne_zero_of_mul (left_ne_zero_of_mul nz)
  have hneg : y ≠ (short (a : ZMod p) b).negY x y := by
    simp only [short, Affine.negY, zero_mul, sub_zero]
    intro e
    exact h2 (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e)
  subst Q
  refine step pos div T T.X ((3*T.X*T.X + a*((T.Z*T.Z % n)*(T.Z*T.Z % n) % n)) % n)
    (2*T.Y % n) h h hx hy hx (fun e => hneg e.2) ?_ hz
  rw [Affine.slope_of_Y_ne rfl hneg]
  simp only [castRem div, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
    hx, hy, Affine.negY, short, zero_mul, sub_zero, sub_neg_eq_add,
    ← two_mul]
  have ht : (2 : ZMod p) ≠ 0 := left_ne_zero_of_mul h2
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h2
  field_simp [ht, hy0]
  ring

lemma plus_ok {a b : ZMod p} {Q : (short a b).Point} {T : Triple}
    (pos : 0 < n) (div : p ∣ n) (x y : ℕ)
    (h' : (short a b).Nonsingular (x : ZMod p) (y : ZMod p))
    (rep : Represents Q T) :
    Represents (Q + .some _ _ h') (plusBase n x y T) := by
  intro hz
  have nz : ((x : ZMod p) * (T.Z * (T.Z : ZMod p)) - T.X) * T.Z ≠ 0 := by
    simpa only [plusBase, advance, castRem div, castDiff pos div, Nat.cast_mul] using hz
  obtain ⟨u,v,h,eq,hx,hy⟩ := rep (right_ne_zero_of_mul nz)
  have ne : u ≠ (x : ZMod p) := by
    intro e
    rw [hx,e,sq,sub_self,zero_mul] at nz
    exact nz rfl
  subst Q
  let zz := T.Z*T.Z % n
  let uu := x*zz % n
  refine step pos div T uu (diff n (y*(zz*T.Z % n)) T.Y) (diff n uu T.X) h h' hx hy ?_
    (fun e => ne e.1) ?_ hz
  · simp only [uu, zz, castRem div, Nat.cast_mul, sq]
  · rw [Affine.slope_of_X_ne ne]
    simp only [uu, zz, castRem div, castDiff pos div, Nat.cast_mul, hx, hy]
    have : u - (x : ZMod p) ≠ 0 := sub_ne_zero.mpr ne
    field_simp
    ring

theorem ladder_ok {a x y : ℕ} {b : ZMod p}
    (pos : 0 < n) (div : p ∣ n)
    (h : (short (a : ZMod p) b).Nonsingular (x : ZMod p) (y : ZMod p))
    {d k : ℕ} (top : k / 2^d = 1) :
    Represents (k • Affine.Point.some _ _ h) (ladder n a x y d k) := by
  let P := Affine.Point.some _ _ h
  induction d generalizing k with
  | zero =>
    simp only [pow_zero, Nat.div_one] at top
    rw [top, one_smul]
    intro _
    exact ⟨_,_,h,rfl,by simp [ladder],by simp [ladder]⟩
  | succ d ih =>
    have pre : k / 2 / 2^d = 1 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact top
    have h2 := twice_ok pos div (ih pre)
    rw [ladder]
    by_cases bit : k % 2 = 0
    · rw [if_pos (beq_iff_eq.mpr bit)]
      have step : k • P = (k/2) • P + (k/2) • P := by
        rw [← add_smul]
        exact congrArg (fun t : ℕ => t • P) (show k = k/2 + k/2 by omega)
      change Represents (k • P) _
      rw [step]
      exact h2
    · rw [if_neg (fun eq => bit (beq_iff_eq.mp eq))]
      have step : k • P = (k/2) • P + (k/2) • P + P := by
        rw [← add_smul, ← succ_nsmul]
        exact congrArg (fun t : ℕ => t • P) (show k = (k/2 + k/2).succ by omega)
      change Represents (k • P) _
      rw [step]
      exact plus_ok pos div x y h h2

private theorem target {a x y d r : ℕ} (pos : 0 < n) (div : p ∣ n)
    (top : (r-1) / 2^d = 1) (hr : 1 < r)
    (hc : finish n x y (ladder n a x y d (r-1)) = true) :
    ∃ (W : Affine (ZMod p)) (P : W.Point), P ≠ 0 ∧ r • P = 0 := by
  let T := ladder n a x y d (r-1)
  change finish n x y T = true at hc
  simp only [finish, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hx,hy⟩,hg⟩ := hc
  have hnz : ((2 * y * T.Z : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    have hd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hz) div
    rw [hg] at hd
    exact (Fact.out : p.Prime).not_dvd_one hd
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hnz
  have ht : (T.Z : ZMod p) ≠ 0 := right_ne_zero_of_mul hnz
  let b := (y : ZMod p)^2 - ((x : ZMod p)^3 + (a : ZMod p)*x)
  have h : (short (a : ZMod p) b).Nonsingular (x : ZMod p) (y : ZMod p) := by
    rw [Affine.nonsingular_iff', Affine.equation_iff]
    refine ⟨?_, .inr ?_⟩
    · simp only [short, b, zero_mul, add_zero]
      ring
    · simpa only [short, zero_mul, add_zero] using left_ne_zero_of_mul hnz
  let P := Affine.Point.some _ _ h
  refine ⟨_, P, Affine.Point.some_ne_zero h, ?_⟩
  have rx := congrArg (fun i : ℕ => (i : ZMod p)) hx
  have ry := congrArg (fun i : ℕ => (i : ZMod p)) hy
  simp only [castRem div, Nat.cast_mul, Nat.cast_add, Nat.cast_zero] at rx ry
  obtain ⟨u,v,hu,huv,hX,hY⟩ := ladder_ok pos div h top ht
  change (T.X : ZMod p) = _ at hX
  change (T.Y : ZMod p) = _ at hY
  have ex : u = (x : ZMod p) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ht)
    rw [← hX]
    simpa only [sq] using rx
  have ey : v = -(y : ZMod p) := by
    apply mul_right_cancel₀ (pow_ne_zero 3 ht)
    rw [← hY, neg_mul]
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [pow_succ, pow_zero, one_mul] using ry
  change (r-1) • P = _ at huv
  have last : (r-1) • P = -P := by
    rw [huv]
    dsimp only [P]
    rw [Affine.Point.neg_some, Affine.Point.some.injEq]
    exact ⟨ex, by simpa only [short, Affine.negY, zero_mul, sub_zero] using ey⟩
  calc
    r • P = (r-1) • P + P := by rw [← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    _ = 0 := by rw [last, neg_add_cancel]

theorem prime_of_check {n r a x y d : ℕ} (hr : r.Prime)
    (hc : check n r a x y d = true) : n.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨hn, large⟩, top⟩, last⟩ := hc
  apply TotientCert.prime_of_point_order hn hr large
  intro p hp hd _
  exact target (by omega) hd top hr.one_lt last

end
end PrimeStep

#print axioms PrimeStep.prime_of_check
