/-!
An arithmetic verifier for an elliptic step. The point (x, y) has already
absorbed the cofactor. The check only needs to certify (r-1)Q = -Q.
Nat operations avoid assuming that the modulus has been proved prime.
-/
namespace PrimeStep

structure Triple where
  X : Nat
  Y : Nat
  Z : Nat

def diff (n u v : Nat) := (u + n - v % n) % n

/-- Shared chord and tangent formula. The new Z is c times the old Z. -/
def advance (n : Nat) (P : Triple) (u m c : Nat) : Triple :=
  let cc := c*c % n
  let xx := diff n (m*m) ((P.X + u)*cc)
  let yy := diff n (m * diff n (P.X*cc) xx) ((P.Y*cc % n)*c)
  ⟨xx, yy, c*P.Z % n⟩

def twice (n a : Nat) (P : Triple) : Triple :=
  let zz := P.Z*P.Z % n
  advance n P P.X ((3*P.X*P.X + a*(zz*zz % n)) % n) (2*P.Y % n)

def plusBase (n x y : Nat) (P : Triple) : Triple :=
  let zz := P.Z*P.Z % n
  let u := x*zz % n
  advance n P u (diff n (y*(zz*P.Z % n)) P.Y) (diff n u P.X)

/-- Read the bits below the leading 1, starting with the base point. -/
def ladder (n a x y : Nat) : Nat → Nat → Triple
  | 0, _ => ⟨x, y, 1⟩
  | d+1, k =>
    let T := twice n a (ladder n a x y d (k / 2))
    if k % 2 == 0 then T else plusBase n x y T

def finish (n x y : Nat) (P : Triple) : Bool :=
  let zz := P.Z * P.Z % n
  P.X % n == x * zz % n &&
    (P.Y + y * (zz * P.Z % n)) % n == 0 &&
    Nat.gcd (2 * y * P.Z) n == 1

def check (n r a x y d : Nat) : Bool :=
  decide (1 < n) && decide (4*n < (r-1)^2) &&
    (r-1) / 2^d == 1 && finish n x y (ladder n a x y d (r-1))

end PrimeStep
