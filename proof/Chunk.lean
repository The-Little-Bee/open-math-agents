import Scalar

/-! Verify long scalar multiplications in bounded pieces, with exact boundary
triples. Each equality checks both the preceding exponent and all coordinates. -/
namespace PrimeStep

def march (n a x y : Nat) (P : Triple) : Nat → Nat → Triple
  | 0, _ => P
  | d+1, k =>
    let T := twice n a (march n a x y P d (k / 2))
    if k % 2 == 0 then T else plusBase n x y T

theorem split (n a x y b d k : Nat) :
    ladder n a x y (b+d) k =
      march n a x y (ladder n a x y b (k / 2^d)) d k := by
  induction d generalizing k with
  | zero => simp [march]
  | succ d ih =>
    rw [Nat.add_succ, ladder, march, ih, Nat.div_div_eq_div_mul, Nat.pow_succ']

def same (P Q : Triple) : Bool := P.X == Q.X && P.Y == Q.Y && P.Z == Q.Z

theorem same_ok {P Q : Triple} (h : same P Q = true) : P = Q := by
  cases P; cases Q
  simp only [same, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1 ▸ h.1.2 ▸ h.2 ▸ rfl

theorem extend {n a x y b d k : Nat} {P Q : Triple}
    (prev : ladder n a x y b (k / 2^d) = P)
    (part : same (march n a x y P d k) Q = true) :
    ladder n a x y (b+d) k = Q := by
  rw [split, prev]
  exact same_ok part

theorem certify {n r a x y d : Nat} {T : Triple}
    (h : ladder n a x y d (r-1) = T)
    (ok : (decide (1 < n) && decide (4*n < (r-1)^2) &&
      ((r-1) / 2^d == 1) && finish n x y T) = true) :
    check n r a x y d = true := by
  rw [check,h]
  exact ok

end PrimeStep
