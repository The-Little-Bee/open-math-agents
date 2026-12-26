import OMAReductions.R_oeis_a234451_R1_H2_R1_H4_R1_H2_R1_H3_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Prime

-- Credit: @The-Little-Bee. A234451, e = 20724.
-- Point-order verifier adapted from The-Little-Bee/open-math-agents
-- commit 11333a839a65f4ffde5eb86a4dec9de7102e42bc.
-- Independent replacement for the tail from the 3723-bit prime at
-- row 601 of https://factordb.com/index.php?id=1100000000294653475.
-- ECPP certificate generated with PARI/GP 2.19.1 (primecert), with four
-- extra elliptic steps to reach 428873. Lean checks every step below.

/-!
A coarse point count suffices for this elliptic certificate. The hypothesis on reduction of the point at each prime
divisor is explicit. No external verification result is used in this file.
-/

namespace TotientCert

open WeierstrassCurve

private def coord {F : Type} [Field F] {W : Affine F} :
    W.Point → Option F
  | .zero => none
  | .some x _ _ => some x

private theorem same_coord {F : Type} [Field F] {W : Affine F} {P Q : W.Point}
    (h : coord P = coord Q) : P = Q ∨ P = -Q := by
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  cases P <;> cases Q <;> simp_all [coord, Affine.Point.xRep]

/-- One point at infinity and at most two choices above each x. -/
theorem finite_point_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (W : Affine F) (P : W.Point) :
    addOrderOf P ≤ 2 * Fintype.card F + 1 := by
  classical
  let pick := Function.invFun (coord (W := W))
  let cover : Option (F × Bool) → W.Point
    | none => 0
    | some (x, true) => pick (some x)
    | some (x, false) => -pick (some x)
  have onto : Function.Surjective cover := by
    intro Q
    cases Q with
    | zero => exact ⟨none, rfl⟩
    | some x y h =>
      have eq : coord (pick (some x)) = some x :=
        Function.invFun_eq ⟨.some x y h, rfl⟩
      rcases same_coord (P := .some x y h) eq.symm with e | e
      · exact ⟨some (x, true), e.symm⟩
      · exact ⟨some (x, false), e.symm⟩
  let _ : Fintype W.Point := Fintype.ofSurjective cover onto
  refine (addOrderOf_le_card_univ (x := P)).trans ?_
  simpa [Fintype.card_prod, Nat.mul_comm] using Fintype.card_le_of_surjective cover onto

/-- For every possible small prime divisor, the reduction of an order-r
witness would give an element of order r in an impossibly small group. -/
theorem prime_of_point_order {n r : ℕ} (hn : 1 < n) (hr : r.Prime)
    (large : 4 * n < (r - 1)^2)
    (witness : ∀ p : ℕ, [_hp : Fact p.Prime] → p ∣ n → p^2 ≤ n →
      ∃ (W : Affine (ZMod p)) (P : W.Point), P ≠ 0 ∧ r • P = 0) :
    n.Prime := by
  by_contra h
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact r.Prime := ⟨hr⟩
  have small : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) h
  obtain ⟨W, P, ne, killed⟩ := witness p (Nat.minFac_dvd _) small
  have bound := finite_point_bound W P
  rw [addOrderOf_eq_prime killed ne, ZMod.card] at bound
  have low : r - 1 ≤ 2 * p := by omega
  have sq := Nat.pow_le_pow_left low 2
  rw [mul_pow, show (2:ℕ)^2 = 4 by decide] at sq
  exact Nat.not_lt_of_ge (sq.trans (Nat.mul_le_mul_left 4 small)) large

end TotientCert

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

/-!
Reduction of the integer ladder modulo every prime divisor.

No group structure modulo the candidate n is assumed. For a prime divisor p,
the invariant is conditional on Z being nonzero modulo p. Since every update
multiplies Z, invertibility at the end certifies every earlier denominator.
-/
namespace PrimeStep

open WeierstrassCurve

noncomputable section

variable {p n : ℕ} [Fact p.Prime]

def short (a b : ZMod p) : Affine (ZMod p) := ⟨0,0,0,a,b⟩

def Represents {a b : ZMod p} (Q : (short a b).Point) (T : Triple) : Prop :=
  (T.Z : ZMod p) ≠ 0 →
    ∃ x y, ∃ h : (short a b).Nonsingular x y,
      Q = .some x y h ∧ (T.X : ZMod p) = x * T.Z^2 ∧ (T.Y : ZMod p) = y * T.Z^3

set_option maxHeartbeats 2400000 in
lemma castRem (div : p ∣ n) (x : ℕ) : ((x % n : ℕ) : ZMod p) = (x : ZMod p) := by
  have he := congrArg (fun u : ℕ => (u : ZMod p)) (Nat.mod_add_div x n)
  simpa only [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff n p).mpr div,
    zero_mul, add_zero] using he

set_option maxHeartbeats 2400000 in
lemma castDiff (pos : 0 < n) (div : p ∣ n) (u v : ℕ) :
    ((diff n u v : ℕ) : ZMod p) = (u : ZMod p) - v := by
  have le : v % n ≤ u + n := (Nat.mod_lt v pos).le.trans (Nat.le_add_left n u)
  rw [diff, castRem div, Nat.cast_sub le, Nat.cast_add, castRem div,
    (ZMod.natCast_eq_zero_iff n p).mpr div, add_zero]

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
theorem prime_of_check {n r a x y d : ℕ} (hr : r.Prime)
    (hc : check n r a x y d = true) : n.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨hn, large⟩, top⟩, last⟩ := hc
  apply TotientCert.prime_of_point_order hn hr large
  intro p hp hd _
  exact target (by omega) hd top hr.one_lt last

end
end PrimeStep

namespace PrimeStep

-- q is the next prospective prime. Store just its distance from n/s.
private def nextQ (n s z : Nat) : Nat :=
  if z % 2 == 0 then n / s + z / 2 else n / s - (z+1) / 2

-- The cofactor ladder gives a Jacobian point. Scale the coefficient by Z^4
-- to use X,Y as ordinary coordinates without computing an inverse.
-- These expressions only propose witnesses. The proof requires check = true.
private def fromAB (n s t a b k : Nat) : Triple :=
  let z := ((t*t+a)*t+b) % n
  let y := z*z % n
  let c := a*y % n
  let q := ladder n c (t*z % n) y k s
  let w := q.Z*q.Z % n
  ⟨c*(w*w % n) % n, q.X, q.Y⟩

private def fromJ (n s t j k : Nat) : Triple :=
  let u := diff n 1728 j
  fromAB n s t (3*j*u % n) (2*j*u*u % n) k

end PrimeStep

namespace PrimeStep.Tail601
private def n601 : Nat := 0x794a6755d0e6986e8e6153196a449d92895329a2fdfe9639ffb85c18c94e7d6a1de8a3878efda47c30d3b86377611a2fe43480a2c85585adb6507e04ee56ed97245790c31acdb0465f81aa9f31c46d4695eaa371d27a1231c8f3263bd4c44f5cc43a5e12c9b7f1c15eabbb9480d26153908f0084c7437f520200877d25cf7ac9f7cfc1971ced6fa21b5fc72bbcd5ac55188f698420ae224474f5e5096b7c209e23b93cdc32f3e2972a42770a3bef64f46193fd22a52b8db7eec7b6dc89105a8bd85db54200b009f1aa813a315f4e0ea63f01d95ccfe438e91592b7c2e16116311aad4188c4973aa70b68ad7aaf579d93c38f03b619c2fd8575fe9ae61bef0f3c07b692fec92af04ad2995ab9a2af34fa976b4efc5e4e7ce4837c61a3d307775467851f19bc7c4fa7d32bf002e92fa49b4fec467ef25288100206dc25861295ad938f92b07c8c786f47d69374942f5f3667096fe1f79075841b7ec1dc919129c90be6c04502414be2d0a00d1fa22e16c862e33614654c8afcff05c8f426032e7189e166db8cc6752ff2d422cee8802e7179cc63640fb38b7ca70ed313e3ef1c29f45170dafa880574c503aa6f6927f76077a8ba0766855c3c965bf44afb8dd24fc3b032643a013801f2657307a211341c38f
private def n602 : Nat := nextQ n601 157832540 0x2e8cdda37c7f194d73248611855053e8accf079067794c967e6fe10c8bf1b1f617ab79968e458c99c47abb5f7f2c5f53c7fede45899562ffaa9c4b61325786131bde0b24ce3eb0cc4289f0b1fb01575847c1c443028abd9d63e39b1d51dee34562900e2a337cc3f7477c23ebaeb9739f9a6c8de441509c49a15b732b342187c3ba10dff0697116b767485552e901ad948395580fd41517f4a64b02273b51e6a47a9bd9dec630a3bc965838351f54d89e04cb3dc7bc0cda7cc97cf73499b17faf71f2da3242799375eaf5753b24dfd6767505bf9fc7c94f7f5cb0ecdccf59b0d4fd550dc418f
private def w601 : Triple := fromJ n601 157832540 0 0x2d9dbab8585fb77e01a300cee94a76a43368a299d299b433115cc9bad40aa6a9eef318194c5fa194cf0b0b372c31bb67f5611ef6989f8a6529b3ab21637085b063706a1b2f9e97018c13587fc2b8fab3cf6b1aebaf4e2e27404fdbd5f486ad8167eb652f40b41953a314ea6541c9c7d38670ffd7ec55cf21df02af0538e1b7830cbfc6fd15f6cbe242c1208e9484ddbd41136e056c254d33acc8dba7108d3d63f337ae22b2fb0d12b16b3bb58d5c9b2eb38e6de297e7af05982fffe5eac813759ec767dc2632833d42a2811572d500a0f1803e22085272bc9b2f9177b560018d0dbba1ac7fc374d238fc6e1760ea372744479dda29569e95e09216e40e05531cb41c05131e2e3d716725829d20baf3d82938649fc2c528c9c564db79fc19375cac306df34cde06d840904ffa64d9138cc6e736b4a9bbed067943baca0e022a1529ef49e4d644ff1980b0dcd37cb1a6fe6592578f1c738aaaea88e98f40ad5bd0f73ffb6dbc8d562ca81b4e509bf88d591aa90b7069cdc1055979b1f07f3b028411434840c6465cfddb912dea4dc4a93596083737971305d3b8226e6cd0b599ae9a2a839058995621d7c457063f864bad7c691bb1284a4aa7b1f7ff34306af9c90efb9d451ace6bc5f7b93dec56b75f7ace3 27
private def n603 : Nat := nextQ n602 1501 0x3a9f02136399ef97bb307f84d6c0f99288dc4703aee6135fdc6345cefde7885327e17207e898fcaa7bbe74a3f4bbc055907043c8f524be4876b6b6e9af403783bd5adc24303d9f9666b9d4197ca06c12f3691dae779626d1b760de0155f2bcc57d8950fe19a47d4c3c058edd302815aeb3ec9e44d35dd3fc122794fcbb2ac98e5c6bdf895e680245e1ffbb5a3a41453081dc922d5264b93be9e9beb177fa6ed068d1c812f793c56f3b33673740b2af25aa1b04b80759264259e9b2f9812eb785a4e1be595940c585be8d278021da3ad88e90a19be54b854ba2c9414f0732086e1c684c825694
private def w602 : Triple := fromJ n602 1501 0 0x8b157def72f9c85fb79292508570e1d9cbec6906f3e02143848eb5cde04a8a8f64c0f1c8997fd0e9b55efcc13c23862c2ca713639f2542384b2d90e997a170f2c66fc112bb1dbdb2a29723c1b5e4ff84073cc9ef046a2cf65b36758277070c9b4d7361104714c0a2d8e47eabe35e6dba6ad9d82d04d894b106bf05d2821e722cf918032948372f0cf07c256d6edd7750e6e45563b7d1ed0c9a1b82a55fec79dc64d625431758aaa1aa45645768d0e3ce130caa98cbee142fd2c351a9dc3e7c65dfd953b843b862cc96e516f3b5cf64dae0d0157b5bb1810e226cb1fb63f0ed510f6f25d0cd79e9f32af34f85fc1f8c646c4fd782c638dbe4b637a48ae1165b11323e5aa2cd4a75e0847940e93af86f7ad944362f580f6ad0ec8430d241e2466ecb13087bd793353d0de7dce3b67c8cb222d9f3a9951e7553ad5587e8413c9a76deb7df949dd99ff8be6fa3b60de8cad5f93ad472d517d9017593fd44267fda4e024060c9da24c6f3d683e238c4a094709ff539e435039b1bd2a4d0ccf388d298643c56fc4335c400b0351867cf82cd007018ac83e51776a6ef7f44bd009910db34a75a50713616fbc739b813df9cbcee12d6fc069777c03cadbbe1374569f3e1e35f1e15cf74fe3b1d87fc91cb46 10
private def n604 : Nat := nextQ n603 1413518850048402 0x107f637b25bcecf4975d279271f33e561a7ed72d33d17d079f35184339014815923ad1b89af09ad5a9201da9cd4a4e9dbac4e3d82e7918aed6e56aa9c0d5c86dff83993ee276b514153b8067a5dc7c2da86cf9a61f55437bd5327b63952bf5e5735c20da8413706afb9acd3bf6c0e12239c221f48e1658cb108aee4ad5f7d2f6d91ac1f4ca892f9f7bd9aaf82279b84245b63352671f1e60645592481b944885f88169ccacfd9986ac733b4470f72eb1be64b2e92fcb10b707afae931496e87394e1a32e4af70bc0593103df4f59cab307ad8e1080b61e20b01285d7da5e6b347
private def w603 : Triple := fromJ n603 1413518850048402 1 0x76c2a42ff29a3b514ee7c18ea3d1c23dcde042dd462ecc90c21e3b5443e2f4f915f7fe14228fc4ef8adc6ef642d89754d6780fcf5f08786b7dacf164adf91e392847351c90855b64d5199f5983ec048e871439ad881f23b9f46087672aa27de5e889ac06cd2bda4f2d1e4ceb1e0428931693b55f0a5e2fa112a694f159b169faeaf0586dcd3b9d111e1f39472078ec99ab4ba1df3542d21b571982a680366fac55de3d6e438b45133c7fd8dcf21410d32f37dcfa9fd44c546ae6fb110bcf6e55ab529ccf6032c57fce7e1ef5590e630a4429492cbe93153a39b68ed91114f95a6a5cbbec444a98ce3ac8798173688efb9b4dec481627d4bab09f3efe852ceae05b0255beba1418f98f76b098f55fd3e75be6343df9c204182206f96bcb93148cf00552ed27adec31f0cb2084e6275f73353028e9c8dc23228b873aa80f8be5e9318bebb7258f5dda3ec5055ef944d8ad9a4e05cf1387b183b9d1da5d78320713cff2ab2150623313433252c5dada33bcc3b846035676030aea90ba685d83a615544b6ebf5c0aed5843355eed8d8175b76ba77f2da580fe889360079421209b559275d938694749c15349183cb70fadf411167823f51c72811a1962b4c4762cd5a6701074307712ead8c8ccbd3 50
private def n605 : Nat := nextQ n604 2187750 0x4aeb01724ddbd073a5ba97c16141a3680d89b38045cbfedddd54cefb34833dea0a4e6611c1596b8f623512c46d4910e09ba40aecd593beacfdd4e71fdc0a1d970a596434543ee8612298caa89170937c54dfd3c5c01e37cf70efd5029a8c7314720533592e6d6d908ff190353f766a295033a55a2e73db1f1bff7d121147279c7f52bd507d59d413e7ed081d5019a645e9d0d48ea9cb573f131b003ec1b408e498a7f3bb702e3f440371d7beb61fc17732135d8047695aef6317812e2dd46cbba34d7969a3ba0cf9ecbdfe030b8a3babb0c6f9e0d31ddc09557820df1396066252
private def w604 : Triple := fromJ n604 2187750 1 0x5d6e0eaa2458cb7a92578b6d45861acf7a028437b3190eeaa1fa6b26da4d45b9584aed14e9e165f4872fc1840ee2ad93bd1189ea91955d651285321e46967a576a5d8b6223338031b1f2872e010e9dd017a96917ec15a7d5759f3796ae856df70a7cd20ef6273d4a3283c1d30a51b7e0fc525925231482de1deffcb291c984646a7171bffdc342655bb1e842b581226f1ac42a5b622c6e7c44c5c4bb1e601b1c65c8fdb96675a70459073319739a795da0e4fd067bbe658e39e3cd09acf5041354fdc73ced80cf14db73d7e3d85b9a7af8ca6cd32be0506825b3c680d3be6f640b7e8ffc482e693990c7f9d05c54809aa489411d1690c944eaee87314460af8f4d8cf78bb381fce6ab6e0c2cd2d6b8f2b14001a007c3d0a9f2854955a3e7c5590cdec4f2a0055b117826b02bae6bc44dc101914f956bee96f99c3f7d8d1e22cc738c3a437999047c3ff0ee29e23257fe44cc5eab984e01b05698fe7f27aa5bb3feb248460b871f09da220c2935d370e818272cdac24012f51ca013ec53b3cad5e9e3b2e66c063f378d80e852761a7cbf659cfb1eba922cb130ed503fc31568849a748eb0d08d1767052761b3bd2c88a7bc9aae9ee4c3e789d670d3327d45543ddaf1e1243a03c 21
private def n606 : Nat := nextQ n605 1134437932 0x6ec608a48b7e5c2d186045741b7a36dc75bede25d45be518d5b7b96ffeb0f16bf5a44488f88ea7f69db818a1ccff89cde2076e7840fc0fe6c03f389f5f52add730605098af3792334da357fa57ec7d0d20cb4ca2cfa6539c8d8cb8e23239df93b8fc155c8e815acccc6b5c457d207924737f490d96a5e38a2388ff0dc2be07c16af784f7dd469b125e3af0bbb1fa794236cfbf8b21c2bc3cecf5a9fd262d0570802c68205c9d47ccefbf9f7af569289eecb6aeba312902ab98d714353451a86e46447217be81d3ea991db8864250360118983385f67d0b6439ecb960c3057
private def w605 : Triple := fromJ n605 1134437932 1 0x1490f97aca930d654fe37d5a98d004cc268e36393fec088b93c8fb7e41c2823ecd0c344d8311dc87c802d8170e1bc350ce1d06742ba73223145a8d6f0bc889eb96c1b84743d75352aa102d5d90a467802606e59bf4e850e9057b38ba56223599c2e3fb24866f6b3469397807765d859c2881e03ca5194848bfc61e0be3261f7669724179a470ee891b26bbd662889d2e4b5ba860d1c6cef60612e912ef6f0ff357f6e363ac15ef74c00ef3fb7d9651d4494b9996a88a3711baeb5d3830a6190a6f0dbfd78ee9daa20ad72178a23d26b0a4f5c8dead3a2c5705eb65db064c2ce30e1754487b52d6b86ce665f46cc89b2093bc2a45ec9c7549b2e578b4ba8e0705e97d9512343d785bda1dfa2a2b240f1ecb75f3891a505e04509f5f71ddf9efbdc5c69d37197581f8ecd628ae4900301bc8049f2429c5ec3113311ebfdfe8f23ced9c93378f14aa9f24ac899a716bd8ea7977704b82aa67a8e9eb9492df968fd1886d45705c43fcc6ea6af12b053d6a3d45dd0f207c64202fd4e1b6a94f6de1dfcd1d9d678cdb7cc7aa1333cc79aa8a2986df1b86979e8da4a229ab4128103e62b0e0f44de1ce9f6bcd83fcdc38ca88717b608b9bcd0b5e6fff36a28481b9ddfc78acf967 30
private def n607 : Nat := nextQ n606 675620 0x12bb767550e16b16cdc0a334cd11862b76f12a2f1f1a9f16617308801c8b53d821bbec528389d0ba535d56cf59246ed5344aef7f84a9f94e296a5cdff0a66a9fea05a554aff4c3878ae4b74627e7dbc7e089846fcb6e05e9635d6c553008d30fae329953abac5bb79ccfe0e066e5d4b15bbbaffd054b39a017272fd3904b41706352f5090a52c1cae3b9bd831ac9c091c737953225a9071c3cb4b68ffa410cceabec070b2841e190d6085f1ceabd64fbb798f49d20ecf3f6150c6ab53d01348d2d28181d1acb4f59d3651c114b0d9248a1463eb4c42f308c5760e07378fa
private def w606 : Triple := fromJ n606 675620 2 0x4c2a4fbdad52c4e27389d5bdf56cd703c637b36ae94d76e74da38fed4797caa5b6192212bbb742f9d11637c21d20332dccaf39cf867e2486bff4d31ed047eca0c41cf114e3958e4535b3a47d713aab8262cec41fd629ca7aa5b6deaa018398141abc3710fc2a9f9a0a4a09939f213f32dad262ced5f942dbdc765f261887e74ce8473d6917d82cd6718c5e0d6a42224e2525a1932e8eaa4c6e7ae7133771a2691feb026713962c6c001c9ab1b854371c0076efb62f49a7e843b5d5bae55af66b6fcf2889017cc88db784ba2952133fbb4a7144ebe12edb46a8bec3344e9bca1bcb9bd6f3b796121b5226966128b83d424c9a67dfda51f1697ad55f3df5fc3296754655159ada086316c63d7f7d67f22d80655ee6baa171ae8d5d1176749bbe7f958580bf83eae4afbcb162dae5747e96d43e96c137715ff72718d8121d2ef7f94c82fafcf166524f30662549fcbf1fb93b09c71a0bd355203406813e0dc159ec0668e603f05fa91ee947688d4287b1b2cc9f362b569d77f3a0f72d389dc2e6ce3e066126cbc3d440ea0c81b8edab1b64e6b02ffb69524d0fc92c78e034a161a6245d9672bc44f0358918bd7232957e0f1e46787ba3484486823949465e1661fb 19
private def n608 : Nat := nextQ n607 1314233872389423602989 0x32f924d2b4d08e48b67d7f96dc7f44813daf48c6c4501f373f0554877843b6e01b2acda48ce58a7fe726e4a56ff96713f64ea37a6606edeb544e20981aaaaebadff0c8720c214e377ffd759be5fa6f1eb371bb2b8a47a02b5d56291fce1ef07a0806b42afa7375426fdffd0bc4ca411c6493b0d97024711ac1b054d6ae982a36660a8b9210fbdcc6ecd6e3c9f0f4e93fe0076da626ecada5a3433192105ba9a80268f30e3a62e0d786d7542f25f14e90e3cb6033d4d0f0160cf7e2bebe291495fb7396e30a4cfef0b9da4e80dc28248878097c9903a80
private def w607 : Triple := fromJ n607 1314233872389423602989 5 0x33c600965318446aa330474939b1c44de8746b3de41d319b6c6809b3eda7af689e015f150e62a5bc6a04aa0f68a698954960ea1fc205f2abced87ddf85a3d7d61f31f1711f62b1729e4207d83594b4569d7eed7011476c6b70403ea3386e91091cf1065cea89fa659b26b6b4733ecb3b4f51c2d1bb204bf99148a9b48e99c3e5e3b62c3b6fab8b88df999a82baa48ca16cd40385677a8eaac2655576043f220b8ccdacdca466997cb7e03c6ea234fa66799cfd1b453453fc9fadc3f608c7a39a1f2b86ca3dd725bc7fe6aff00c1199d5be2e0f42da04d0b37884e1a908f88c301c859982e202f982287dbd0507ed68bd705665402e4bf71c209b267c0f328f6c6a8b96c58dafb56ccc82045952d49d08b3e73f42950113af22690a7b9587c0e0082b92f17ea018b875571e7c08ed45b63c94481622f5c4d0118a3e22967d26491e87e035f9a3b199fc1af58ed64680f059ac341aa810b58ac7b3d3ab24c190a6bc0668946172e2be55525bf920e3c6816151d9325d30d528274dc1c83084906e81fec6824963386f234f87cc3156401942b54c6029e20ac42b1b852cef2a5f8e308ff139f41e7fb4c2760e14b17a23e8054c40f15800d333bd56fd66c56 70
private def n609 : Nat := nextQ n608 8072785584 0x2cacbb4330f91d9ded44027ce6d3cde2ce1666f86dfb54ab36a26525b732407ff75ff9d359f242e9b3b66d250f014a576d1a9e31907f7f5be8cfb10679788b928d206e2972d7ce66363cb549e037062f09bd9e338f438041a04f35426add6960ddda5e140f9f27ed1b2d3ee7fbba03ea002b9d1bd3fdfde3ffab58baadfe5767fa668ac8245fbbe447320457e748559c9abb68a3d530ce081317ca8a332e9472d74bb8a5c72658a73de1748a8f8316d909c1155a6ef0c5975678201a2620eb9aa723ceb1cc9227d90d2063741c47d08a06821eafef62
private def w608 : Triple := fromJ n608 8072785584 1 0x265e0ee66a443828b663591082598921c2fd05ea3189d0a00f231e8270e0856daeca236fbafd9196dcc8f6a3870adcbfd5d3cd3f8eb7ac4ad1e19d86efdc7ac31963023c2031676c4dd6dfe120dfe2c4990337ecfb6ff037ac61d8de62a24b80cd3b305cd892b7a2c1aa761857a67d9782ce33485e29c71a4b554e7d2894c446bb254b183f8a7bbabe47a337eb786606e5d61a247227794113471087da9f29e28b2ee6a66c9a637c19824edeba60c8a364a8a540c45d8bc730b773696eda177c34e6ceaad75116e32d575513e756ef933c66493c3861a08696a2f6df90dde2444dffeea652611b5cb52877c7d990d53000f521fd8ad253cfe598511779c8abbff5c9d1edc5149fcf2b83e7cf161ced65a291f483cb6f9f1dbac4662491ff5026b88ac54552178879cb753fd878ae2d370466c40c79aef450be7980670d2b1a23a26346d85f928a29b415644f31586a694f53ef33cd9423327bb17c56399c55beaaed0082608b5a8f75ccb875bbf4d8d831abc8c4050cc55c970f753463aa56a13752f38eac5d9bc1abafb3329f245d10338c3c6390c30e7f0a2257f05e0230061b8f213c7e4902a964b461eff860cc11669bacfea5 32
private def n610 : Nat := nextQ n609 1766697 0x9be31b7ae755fc18b0a6d6a155ae4964e2c5c45e11c453e7f185a64cf0e97818ce80f915c0ca2631f66e1c505dae99b126a38d5f121663535c8fb2192d3eeed0ccf63329b9dca275e636cc6bbd808129d9a047cdb075f41730b8e18d77f3659a4fd3fd5c3773710ea5c17fe0c3f2e868f4b52d63b8429148af878d13114666daf3921f41e5e06bab8060de20e19af73b7ca16762b18362dd61688e627348490ff9cc85837bd70013fd7c1a6a3b5459ce9d8bf008f9e67ecb40b8afc289e3a5a392e9fe5bed76292556bb8e9bebf03e4ddb569b1e2ef8
private def w609 : Triple := fromJ n609 1766697 0 0x108a55e05ebf9542d657ba8dab70bea75da25acdb6e67fd2cf8fe7914a71301f3bf1f0a3850c37bf7f54c8b97283355250d0fda8ebbe85ed338efa8fb3a723398202a951f30f1ab36900f4d0376e365ac22d8730e693a4c912b1657c9d12fadd820280ad6d57e236b13ebd0a87aeace51b215c1df1ac0ee2dd6296454fcd02d27702be5fb81edf8da3fec70f945dc897ca9956e8db65a9249a8a944d64f4d0b8d538e0355f849ed1c8de2c9ec17400bea85bff8116a84e8eec736310ee1e0650f8888110529244b99419d838c36e44ee6d4c7e2ff012a310413d4891bc1521ea1c9576f3239ddbe38f63676474a9500e78f0b6e63929c057c0c6660366472dd521fd7d802dec64a1d60f32e9d56ea37d021a42a9c3225087decf5fa39c9cae0f0c021d71ff55c53853a3bd969a28fdbea352b92cedbbc09713ca8b148d159dcfdb74c71a5271711a21959a4404de060c85bf649545b1e9f7c1c979c5bc480eb553ba9f41c3464fe4289818dbf6d1d8e11694d13ccffe0b1d2c6c52e50a6596b83ea50ebbea68f3b89c7400ab307a56d0a65e5cd96ce8d5f54213509a50306dc8a7f5fd958a197e4a7cbb8e25342cc30617 20
private def n611 : Nat := nextQ n610 3582 0x878bdc636d8c5c5a1f91a9a456c61c3d28502c294a00d98ad3987b92f7563e4c2a4844bc7db5c8253bd7978b5ed7e2cef2bd1d6650bbf34e6167ff2397d6e3fe673fa555b0889e19e93966d1cad06970c20de09f9ea6696de8be3e43ba7341dbea8599e3f679abb89128d444a39b470b534266830fd20892f700f6d2e0047f57192b79800b9114a5bf87b0ff12da26bf913186016b2e17c1fc592db24d7c07ae2709db5c9b8ef01aa793cbf4245b8cf49ad416849117dcd514c8a37c2ebd82bfbcecfe40ab836f17cf9847d8f590c0021531e71fded
private def w610 : Triple := fromJ n610 3582 0 0xbb5c9fb9a7644cd0c59499972fc49ca36792c30f766507bf27ecea1c7b3205917b730bf2d1f466267d828951e04ca0cbbe2f88ce0f304b6581ed611ac198ebd8c3079237455368ce2f3e26ab72feff9067873316a3893e4d6c2571449f280db2f6c5245bf6356f9c09f20de16fc0b24df43686898c8fa3eb3f741ea4e6b2953a9525ebef658db50561a432146b3f666b4da20c0af14b8ee7fbb142840ed40e442263608e36f8f1c44cd8de264311d45de935e9379b137cc554c31ca311096eaff8a6bf88d190011e0dd895d0cbd723727308e6a52e9eb81656e916ff70f4a9905528ea9dd2245fdca207475e52d40811efb5ba61f28692e2ff9ad4ef687d0cb5a0974ea3f76fe9b2c8fb81b3301f10eadcc86dd64390371aa0ef2b80c6f2f37ad6de541152efba4ade25eaf0e53d074891a87d781335504efe5bbdf640fef5053f5932a135e9d07e489ce45cefee7fbbe6870cfa1f83c4677aa6d0901114be792ca3f63dcff8330e0f81028d804ae6ec8230294b9c38f779760232fc8ec9b68a7dfa2e6400eee388abc2b3884204c730ce9a8cf16fe0672959cd9c5a0e3d2c3efc95a1911812ba6cf6a1c6dc227d 11
private def n612 : Nat := nextQ n611 110 0x23e6c9bd7dc8c8c30385aba6e5c04fb855e8c2098628783b393dc9de0b8ba993f9bf9229120d28e9dfc0695c8d5f5a321ef5c0c5e67f4e9e0b1b82d162d882675ef292abcda4955b5535a32e371e5bee0bcad388dc872d56033bbb01fa5c108c114ca9cb7fba9f5ee891fc2392ad061c52adc39d2fed7846d52eaefdf547d922049ef16676684849b566b7b2656bc263db2b384c264e62ba19e41bd9d2b8efa6bcb06324fa22f35a88847052ba4efc56f28728702e968b4e9d338459532e958fa8b0777e84f307dfb43f6671971c5c78b09673cdfb39
private def w611 : Triple := fromJ n611 110 0 0x12279d7b9d27ce56647488e77931227c080574acec05f62cbdafc9fb9e70a89802b2c7f9316be90a1925279e8025cd51b0da56f2a4f0f0954c3d3863d97fd40002210f257f11f80cb012d4c932ac6e2e6422e014b2f7280a5ca0de76ba85f317195aebbd4458889f085c78d74e54d33ef5b3f880d82e32024673e7d4fbe6cdbc001c9230d28c0fe16142002078877ba0a6ba20b0fb50130d14457875d11b8a84f2f616bab5d29ceb9a205ec838000739912f43ca06cecca6721088730b4a4fc85fe2b306109511beba96aa09693229547c7a5217f466b3b897c81669327ddd6d2b1acef38aa35edb811d0c696250b7afb7e0a3adaa049125a5dfd3ade14bf3ace2e6af113c85db7e406ed6c0a69d1df041fac42b5d6c8fa6097b746b05fb2169d368c60be60bd3aa5403c0e4a8b1b9c5c6b982fb7e5b3f8e3ec75ed526bfe3d8f16ff313e8f65a73e58c8b0785285d9ae3f17cb2cdefd04d5188e0569605d33f763f3cbe91992a27f24bcb4f32a3253d417e1e7f12bcf6ba6512794853d5ab4c805323bb7597af90e067d8073f1008278c9bfe3128dd2713626353faaad011df67fdabd19c47eac80258ea6308 6
private def n613 : Nat := nextQ n612 2075689044 0x2b05837961557d6384d42f5dec7b4e4fe026faea4fca0b8e925c9a4357d00ede9408eeb4dd71581782d4fdfa74e4995726510ea88fefee717c9aac43c5fec426b96e497d00828c166c8edb0a255699792665d158bdaf2553f17ecd28ccbe156fd0e6d6c1028844a909c73034ae754cc4f02f4e5045ad1e1ff8396e01331c56a37b43af3c4ff160ca53f34c7bea805f5d38121f8efdfff61565f3a39805bbc97c8d63d16f96edd3be2e0ce81bce9e5c5555431ec3d7a0fd9566e33aec14bdf7c50ced98807d27b3234aef1e5cca3cc73e6e098
private def w612 : Triple := fromJ n612 2075689044 2 0x1f8d70e5a88f704ed9b6c68aa65ae4322ebaa2c051a6642c1de706cbcd791bf62c027b54c7a719b11b624bae5e6f7f060f1c090be0e515cee41955754876bceb4227980d80ebb56cd493cffe498c9e93d7d79afe785f0c4c93e7099d7f5f652957d8abaff2e6217655584380419fef7f3dc0681e2ad09104412b3dfa8dd828a239d2e1c6786afff44f0e70d22ef45a57d2bc2029f8efd9e300e266ea0a0854a53d0b2aff8c7fbbcf4dfa87227cac672e4392c51f26f8078fe22cc7111e9380687691b5b805d22c1cba3e0435de4542a1612539d77230e016e21a315dd302b1f25850cf79b03ae976deb26aa11a496619b2a91980db7bb71134db04b1a0da01d845aad5b760e89833695c2a017e1f7a05edc671b702c7f81fc714a647b597d7fa88120c8159ca62543aacf85ef746441e43f6ddbf8fdd440855a80fc9da8f6f2fa5612c4d91442c7234b1a21055ccdfd73a3bf6b5ba7691a734a920a345b467fd1752f73618fd0735882b8ded956a51232830124e6534e83f91b58b6bb1bcc09f109a0c25f0bf155082c48511bdb0ce5ab2c6f41b12097ee47e91af0668f68bc7effde64701b313a27000b82d 30
private def n614 : Nat := nextQ n613 11722134412 0x557c0225c7f04a0bae12b23b42faddfe998706214c02dc8caed20abd2a14e83ddfc9814db17b4b564c02c39900b9109a585ee926c7b73f95faf684050dea2299f3ec23585bec3a24d1152e4c332fcf474708ddcc141da2bb46e4b9a8c8a723b5bba02d38ca5e8d100f3e7105ec9ef8982224dc150b49273a6641062b4809e5f59eae9760e878056a6ae45410e73befa9bb080f36e63056728fef0ea529363a80fc328f0ff2a1bfd4477989049ab57e587057047f905bbb697c32d15a3dc5d616615af01271e5cc6351253841012af99f
private def w613 : Triple := fromJ n613 11722134412 1 0x1d1a528e5a5f589cbaf1b9c30fd7516eaefc321538cbc8aab7754873e299f086020f2c203f48dfb03d1653a136e6150b739e7b38a37e46b54e57ecd4c0631dfda2670951ed0c081dbf57db7b4c900f31cc046eddd0e3b8ca75853874dbd2ebdf1c13f6b5860f1bf0eee18bc1f4778b793c9f70777002291b97d06f90783b05985c8076ea27e849d027204a3b7129450a1b02b31bc61b95db3731160d163fd07ab5dc0b9a9eb28ba34c97b7b395b31f201fb4cfc040f1b22ce535e5fff6b64de3c76fe9b63ec833d437ddf3db531b6803c926bed126427912487d70e0a197d847617da9589c4e74b0de17735a89ec3f1ff982858ddc26bdc2313117a63286824341d6fcdb2e51a5efd27410f92e90f276e7895e203d28ab99a356e01cc6db43310045c93828fc10a3d11f3780a80dc11147f7029076f98296da2068243a6a3e3b1fd9ed9f8879c248876a8c8aa558f399f17f2478973946f47d4db617e975c69ddd73cb8276792e6373126c1189806e3d8b7a5da1dbb2d690eff7491e11450e27ee0b6f8b7276a614bd2240508a7610a67c69346ffcd860f724f9ba643f36fee6ee6d00047bc21e21 33
private def n615 : Nat := nextQ n614 25928324314396566364 0xe0a01dcc18bdac152201cca3d26c3f3089648d48b02e996e5c0547bc8c32f420b2880f88739e1405648d388f4ec5d3e144821473dbba561105ee946e12a5e7ac1bb9a96ae555a419be71bbd18f474a4c0d1bded3ee9464933fb4e79ccc42404f73ad5aeef477de7b3ab50b5547336f01b67907d45c8c9e5f6eda593d30f0a7506d83ce30e2a4dc9da9477bb544b817ee92ad4ab0708e18d6639ce553c089314127232dd9507ddbf5596c0e0e9958cf13bad239083b64dd2d4af8a6691b5336dee572486317c0e83fd62
private def w614 : Triple := fromJ n614 25928324314396566364 4 0x2c00201d2fcc78854eac56389a324fbd672d83b0aaf927c5093a2610ead2075a6976c875d920d8ffbb5e374ea348ab820d5629a7771db5f56a75d4dc328536baf11907bf6d20740de06927b522e475f36240d6882fccfe57255c35ab8c7c8effbfb2b9606fcf34d026ec95120853a6dab61b8286a3058ff5b91c19f2697e1bbf0d1b2737e8865d96f64db1592f5858b042422bcf06160f9e142af725b9a01934ea74dfe3192bebcfb689c220ce9bbe0dd7c0b9718192e150504b6e7a391eca99d112101e4c54d7a061645a3eb5665c5a884a86347cfacfed2644f5ad0c5c932d1186d93ba8fb5ac96a19c910ab3cefa4a4d1639904cf4d45e8274fc0dad3fa7d2e4e3f54d4e413d743b8ff945fa1fc4fc568f6af610df22f9b1bb3310ed811c62cac6b76b12f9fabb822e9945bde47e547c5c5bf37697d80b7c35fdfb5474b423cccc1565051630470233ba2f454c3d7f25b2184eddc5d511d47031e6300e7a8e7b6aee74e64f9ff17e8af2eb7362f45c05720b2a571e13a2cf8a180482b4c7153c669b91689c1f8a0bc4781c6e6ae620fa3ae66fd16799bada516adb58e70a3722f0e3e 64
private def n616 : Nat := nextQ n615 1222904865196344957 0x26b8d64d179768d139d464c7e4c84abf5781988e5ea3cce0be3d880f9349a7256209f4f8450e9ebc7263845de32d603b46d4f9bc25285e3dce36b4989675aa5f2de50ef33f8341c9ec49af7ede183a8936a7185b55046eecae98c14de0a2e9e394bc82452c9436aea93b25977762312c327ad046b7263f9c2a7082c7820350b3f388c7ae2c722f80f807a54a39f7dec5f2167588a30185bb06960bec53caaaf84c8a7b8b99efe2f18d85b8f999097263407aae6e8ed7c29cdf0b8ea8aa90946cf632ef67f7524
private def w615 : Triple := fromJ n615 1222904865196344957 1 0x1bb69ec6e7b1d2ce820609569809909691b6c0373e4cddd7e5e1f7ac01338a30ccb06606cfda366e7d629ed0bb08d6b6f4c198a1b861174084a588cec8a645b9c65ede3ae9daf52f109cffef51efa709af346294945cc0d6acee914030804a5fc535b66e22ec7851b03eb7dd6a547964cefae7332affed5115e9f8b97cae986ccaad275b89d7c5feb6fd404b52b28e55d041d646bf9db3683c1a2dc146147e18c4bfb888a3f767052018cad14d76f4e25d17da4679f6fcde44699682f9bc549cf23414044a33cb5cecfff0644930790c5dd8f713c405f777da3960bcdb483c45865483a53c2f9c2f03fc8650056925035fb2a2c95dd8122c46c1be788e524470de5dc32b07ecd6cb189e4461cb3c006cc1acd9c79c010292cfb3f2306538a2231a71173c9740ba83ea6cc48f8f0f483943a4e0daa6b127056e02e31798f1d77d2e775906373f535885bb0c02018a8a62a8f08d22fea14133ff8ce00dba585862abd1c8e9ca531d62b3ec2fb2d08c76a35e83712b027b988081a0a93c98e4364ef6e7271127e2c62897123169bcfae49ef94271672671faaac81a377d 60
private def n617 : Nat := nextQ n616 14914 0x1359e286eafc1fcb12500f6ef5add592642215f8cc8b7e2b2dc00a9fe03a5419a6404aa1d5d39653c596d19748a37bcb79aaa16e958786681572b35e730282334748e5ea7725baf2fa77c93db6cdb86ffd3890a8b424961e26633634b10d9745ffdf813f080c1abb4e9e7d68f8ea39eb9261e5050f2bff0fed270ef1acd9cf12234d1329606919b877b580d6e1337d9e2d5cf64f07fbc23440ddd8ddcb12a611435a5fc494d91448e32ff3e61b55b2b738acf4d7c55d3a1bfa13b4c74db3e405ae4631bbd7e0b6037f
private def w616 : Triple := fromJ n616 14914 0 0x1cd559fecd3d47ceab3f4d7dfe9b66be0851f41870eaee6a5c69a6fc657a1f0324687f6505110351099ab12c75d575851b315c2137ce90a2f0f7fb632aae80e42916ea3af2a95550a7dca7744dfaa6cce7bec8e40afc2651572aafd8b1f5680f25de9265f79074261d5518bc749b97cbfc1245a455ab4e08939b8b01b63b1a9ebc4d6af404ec80cabc80eb4ee70ac15c0ce3fd521a0f551ed39284ab8b3b510fda00b82258227b612b27bb0444705316df29c8c3ea93865ab5c6d0a65cd8bd4ce781e10ee1f73962fb6f40996ca0cbe74f576ceed40e94478106f222c1129bb995203ae4b58eca6eadc7e638a2c4945531e74fa0eae01e1bcff42b0ea9a9ca471d314653fc647e606e2ff09e4979127f7ce2162e1026626df3b862aa48c2eb74a2f02294909d60498b2a25fd98fce6e81be5f98e8685f7070adec4d1ae9dfae36a824b424eb84414a0d264727b18acfc256dbeea675394915c9aa3bf1ae8bccfd10cc17613045a05e7e0cb575e929db6644a25850df478fb7531dec754472e862523c530a19d462a3b3aa7bb20eb3ee6a86769e6b 13
private def n618 : Nat := nextQ n617 221650676748717691 0x273f279cf60c0bf0f24f2274f6b2fbbd894cf5e86921d5491c64890e6d022a9c18dcf057e67f611896448b1e76a6195ffa9157c8f33b770fdc34d7129d2426ff782654556d38e34e0ec9f74532464947895e1c946ea48c84932e58b4f9755f6103dc7a3db119a47e4d47e0ad7369728171b8fe5a3c687271c2c3e0a3581976f0686008988bb399e4a583a9c4ee2401570297825abb38e3f61aab263691f16daa4004540cb7d878d4490471471d28dcff71ff0ee8b645908492d7d6cc19c74e7e54d43
private def w617 : Triple := fromJ n617 221650676748717691 3 0x56490b175aa1471e9587e3483b586ced72306ffc33ea878823eb8b8eea0f5a1d1af6f8c032b992b24e3501e7c3cf3d4b5feb18f8667e7884bda9539a41981c7e3306e7263c27d5b59381793b4464a3de2d6cfbc0dbd63d9694964b36e852712498fa7efa4ad420298a528b68819b1d3fd86eb68c38175c7cf0674162fbe1e3af4bd0b17ac3c812660afe7cd7b5a1799e5ce1adbf072732df85d0b0dd32175eafbb52e4c88052a606ba0171890a976933a5d7e5a4ee1e16dc820e203ecbc657863890a1964a368c661076eaf6a3c9225cd49da6e75332250abbe20b4918cea0dc9d87ac2871cca160de344cdefbd1fdfdb21d6b99c00697e3f304cffd4afe03e66b0c08b37f5dc6b97ccce04108e3f874ae7f2d478f9030a5fe339ca53ac5b0c88267a863af96fbf7c4370f816a2484d3daff448ddec5a11ba20559ab6da8f8f2446297833dfd9e2047709e0619ff2f8362e5563ae7dd08570fa8bf5e1c18282af936261a73a78fe39c7a70c58b9f91954badba22a215fd16b5dec6efdb7197cacb497e4db33cd702f9c0301526d71cdfa1d3b 57
private def n619 : Nat := nextQ n618 103600 0x41af4ce17739e432d4fbb63598c23de94397dc1654497f7852e4f5e75d4186cb915f1507c5a3e1dfc87a6e8047724edfc395fe729ddf6c1ca41ef4f33ad9d4c8e272cfc92e950643acc2f8c47b37365b19e848feee1130fb45c0c1489e3fdcb525e54579c366a5492ee6583f35ef18b0d303a55fcca01c4b6d1e9fa7bd0ea3d76e0bcbc74ff32777c6995075a95e9235a4956d4574f6de9453ccead37e43e33bb13e5bd57018652ebb244e15313520aec3a72f8d6ee55a823de9afc552dace58eab6afb1
private def w618 : Triple := fromJ n618 103600 0 0x10cdae42a7ac224a88848c35a7667ee67580d9af892f77b23e35cfa19b88ccda0dff1973ade52376bb7a5ddfcb86e352c6fd9ea038cc26376c135af703a76ea536d6f89718706636ff47b35ca6193488d9489059dc8f7a9284b42853a90312a16f9eb7813e7aaf1ee774613ed829bc6c2f07a48b8c6dade0dcf7c8ada19a727274bdc71cde68392e344a3a2e9e15f33c30cb6f8a6f6f3ada24fb1bc662ed607a0837cb2f9fdbc7225e02f8c26e88f1101869eac733e05b2dbcff1dd1f7bce7c883fe4668dcf58eada50d18fd9a3e989762108727a42802d2daaf8be263e7a7285810931288f4db600592c7addc54d5f171c30e515e8c5699d3c9626cee1201b56922944ada2dcadcd1439071f65ebe90bc5634625102be0a5e8e155fa66d44f9bf214e97cf942f9fb820680536455fa476bf517e19dc4ee933fddba3b1bcf3f3d49e931b95f198d5359667c5180ecd11c6a59c13d97b27fc031ffe102dedc5de5fe507fbc70f05b84704a5f583b7fd181e27a38f81e78ac7954db5bb7294964c1f76b94183546a67aea7faa 16
private def n620 : Nat := nextQ n619 427702521 0x218c9cbc2ee4d915fcf87da4660479f10fe3f7dfcadc3ea94e1e63b6f3ee536d3b3f73de784619dc86b862ac7d26b099c2a3255453a773c70ba6808a37a04b6606c7c231a196e1fe75ed908e56d725a3fe30a4b0f0b018cdcfeaad525dccad248aa7ee08f6a8f12834ee4f48d84fbe5240ccf8cfc53c02667e394bb250a479a92b648d296bc5965bd148ab42d518d5754fbcf61bc1ed72d62e0a798799a369d67798fda9ff6377c676acf0643834b7b81bda6b23c28b516635f0b94872e464f2eab
private def w619 : Triple := fromAB n619 427702521 3 0 4 28
private def n621 : Nat := nextQ n620 67730775678 0x79cbff50c380160c61d526fa3f3f347568a583b32a9092b5c966f54b6a818e4d1db091a1df53fcf6b0fb0176d4aaea959407035f1b21e3fdf8e01ab32543ddcd6a8f8fae1b39482c1dd2536742e532a7a05e81e52313a829e71303fce5ce70f69a216e3849aa0d4060a424b244a77fe30247f0c6b933dab42940e4bcd079e99e717e5fc0c1974c8650609c4bf2b3f3c33790a0b7e70e01db72bf5dabf5f1ac42ca3dd76240710b1421613455169da6f214f985f87925347f3ac4531475c84
private def w620 : Triple := fromJ n620 67730775678 3 0x365c99e39d1a37261e78e42f1a85711e16468c98a4f440916ebc57a7649cfb8cd214364980c452e42946932e281bd095539d174f74974df36dfd3cf321d234120db1e9d5f1fc43b235bb1228676fe033082ed97ce89127e13209c34e1e24ebf459f769867b39bb7e88990c6f9dc57120813ee2c09c65b92702a38a4bf6d203e49165098447dfc3ec3597ae034d90ac6fbfbdf9af932f720654886fee90d02cef3d508f3fa133accf8df6b66dcc026a9e2005d9f0c00dc34884037e2db064c60ff9a1dad8ddc5cd499a72c512b41c6f7a62d34080267ab7549c26a7717abbacc509aadd078238a9f77f932547ef9e3c6164cb1a526a9269b1524e3600284d76409cee241b4019c3569fd77e9c2d8dac8e649f67556733758a33dd05bcdfaa560e7659d8768360cb531a3d8a1c48904c599303681bf4d36fba3c51ec4f78769fe6fc142cfaa2a83a4ef37b73bce37c6be6fd7d4b830f5aef91905ebc8e7b94f4af92f5f79b10f50379cc5d60363710d517dc2f80d8a2fc014f560877d3ca90374a9d383cfaaac 35
private def n622 : Nat := nextQ n621 9 0x46b9c4dde07f99e9fee0658f149e6bf8aeb8ebeb8fe1a5c727bc86611804c304db3ba5554f1331f1c5b77039e21b3f01dac91ff2ea1013f1505a99b89843405b1a08283e0037b773c1fcb81f1cc3223b76b9551b4be45d2123c9a8f4920ca05f2cfa2e3e84d96416655859c2c3562b3f02762adea464c24ba74c66856387199e881bc82150d990d810c656e34eb5abb85b5420ef649075e6727d2d52e0eed219fc3e70cb856a91e3c3c365b0fcd4d9e5f6ca34de910c8d6578d9867b6afbc8809
private def w621 : Triple := fromJ n621 9 0 0x9ce5b27291dbdaf008a4545d1557150ba40602b1e0a9d951fc99496b72f5b0cff982ef81a7c69496d11ef7931ce9f5c9a56edeed372e8603efbc29bf429bdd49d5bcf0302dd6f998be08be1f169b1bbe673beda3c72fd0712852957e9599f2c793c5dc11629a7f26830c465abdc0cdd87c133a9e78737a7e5e410c9fd40c19cd491c26576a3cc31b0ef62553f0790fd99a4fe8ca1836a1056c9f11abf04aa045ce11f5f5523493168032a3364c86114e6f403e4fe612b5368818c73e5f57e4d6cc9e0eee1bc2cde8976e6780206196ce537a00222ef3e3568b429b4c66e2888bd2db83a2f8df13f218aa0efd9472abf0eef2eadc10be9e97bae56ba43e68ba6728bbb172474041542c7806a67e3f6f8d21efdbbbc86521edadf76523c95cef1162c96b0a00c7421aeb2f05d848819e072b1a8399ea7cfc553344c24e10867cde7938afdc054401327b9164d85c1169d09c7052fe636863fdf2bd8509f1a80e8d7e5e4f38bba1516dba0d2def3038a664f58db22c6d88665daf2f3ba7c57cf4d126 3
private def n623 : Nat := nextQ n622 361441573507 0x43bd6715203eefed20497943a9e96dc309477dbd34205a4d9635997df5875e8459b5c0af1c8c782a9df64b3e3917ac342efb85cc87df594731d9f4e1eeb5099d53ceb52ea1b6a4f4eb6f9f672de9f4833a28e649b462e9d2b31de52265d818b935211926491af49bae1f22dbdda6faa63158160e7e45cb674a28779c6f0b323ab0220f1a2bece6a95c08ef2fd98215f4c6e995e375d80636d251e72da8f6c1e91b78d08106103bf965d2aa56a1720be7bf8083fd1bf1936e2589379f
private def w622 : Triple := fromAB n622 361441573507 2 0 29 38
private def n624 : Nat := nextQ n623 395141774752 0x69870ae6458fc0ec9267ede816a87baa037e76a528761f43895dc4a3827a3268adcd4eb443c3dc60db365b82ea79dc2cfa55db227cbc1d89087f2ae01d25e2c2be981d77931e0b03a53bf317e8d93151563c67fe7745c6ee7efc7d0a3dd11208aa19cdf386cfcbb8edc55b0195251bda9b971310e595f6b88ab4313c7d5842f82d057a8c720ef8a8fb616657267e33c403b7c2962dbca309704d0ddb2a980bda2ba8ec240204d52b27d3b16b735861812b2847ecd93d6e85320
private def w623 : Triple := fromJ n623 395141774752 0 0x4a0164d64a87ba279aa1bfdd945d134ca9c903cd7005d8fd5e9718afe25833dc43503888022d0023ef5f5a14f3187c92bfc2e2908009af483cb020f1f2329e72a8bc62353fa5101d9501b5767c5620051bdd99d5ee0a4855d04ce25a86f1f9057c2d1ab5efcd1237e99b23cf40e76d9c60fb0589ca01d265aa59198771418d9fc43ed2aabb091faa535aa6d7502f8075582747c4a1411cbe53bab98ce0813c955a3f17ee73b06211b6d95eb738f94afa7e4094d62a8cc34065b1475fed557e79c575938f0af8270d22be44a3b6288926dbc79b5b531e40a9bb1d689dc23ab0a53ec57a047477b1034c2a0224c74424b28afae45daf29e3360768480ed95037fabcca0f280654eb96e71b6fe518fc49c816595477eb2bbf4b3dde9b43e52cd389c9c5043c08a076a9443762fc6b8e626249044af388ceaa430625d7f1a9b25328b547ca97abe71612d5e716b4956b8d2d3d0a33877d07f3b807a3e20feb43561611e0991da95836e8e7847b2a467af07d5c9d9b9df519d36d45111be0 38
private def n625 : Nat := nextQ n624 194864243042 0x70f95b52735ba006188fb65e4dacd45f950ef2534ffa291bd646331d2abafe1ef3720ab5719375217fe12cf73a89a190a17deb71f382c145b2977282c6370850ee7b0352e42297685fc4b194db3bcb4483031e926cf0cfe824773e14c5ba60d49dba14b83b96ec8854b787d2860282762f0e0ac17e246ee6e0405487fea7e5a22b2824aebeba81079e931fa8a90baf20b3b6c653af4b50d3d90b8ef4d735fa0a950b78500803fc66486f14fae1543f3648e9a37f7db28b
private def w624 : Triple := fromJ n624 194864243042 0 0xdedf79b147769d1484e703664432704eb38059711564e696cf9dc984185adc15079bac8f6e4c08cf19cd5dbe4296f2275723e91c3bcaabc93e6377d71b8e96a992ea62b88009660c6138a327d585852d4b1ac4222728ea22ce2587b691d6721b49ebe03f143a531fcaa753748b3780783de0fa73e46a834b4f01b1034e1bde529c61f78ad952dab806e5ad735b2f777a75e13a42f90d6ea1aee8017c59187b11463a9a0491e972c5230c4282c86bfb7d7d5643e23c573062b92287ade34ca776090898653c5c203427df1b8b3faaeb8d4e7a280c5f36cef14770b53e19444f463d813604071ca757faa2ae043a822648b5262c127f84d03dd090dd40b53ee36438d8ee5891b37310c317c0bd4eb807bf4806219ce539ff42690a4b20093ea2f885746bf2a373d7ac55199346a0d28304b31e16c76d6d4598b8c07035bb88f8727a6c5d71a5372a49f15186ecb4ac73d3256034ebaae3556d048cce466fcbf71d0e9ae17b806e75e60216d3901f984a663319fcea8fe087 37
private def n626 : Nat := nextQ n625 838988 0x6832cb5ada0b0c3beea4f608fc3326c9dcc8c751ff356090d0c7571e92139d65197c878f3b3dde7772bfec60afefe3be302831266cd8d1fd9b921c304626a9fb56ff2b1649fd79c3edbd97cf9f54f9b1bea9fe18d5216565445f02f5d18e2394b1639b9c8d34c7446ec46e6ec3a1370d1ddd265a71e31ceabac47daea80ff2b4d0d1d53b02ee396f2f3a347f3353f55ee7323c7fc285051bbffad30e8ecd4a27ba5c96c417ebfa4e39444366ffc4b8eb97bceb2538ef48
private def w625 : Triple := fromJ n625 838988 0 0x4d0fa62ed60595b593b1e37f44e75e6730989aa092317048251fc23dd4d5985883ff8a24c344d5d1af10116184bd253f4d89ff01940d32d43bedeff597e8ea9e8d04381432e75d0fd67b72b51d31fc6332285640e4077d418e1e6a0f47545f8de2a4fccdd39f107fad321c0a260bac97dcdb0ba6f0fca52396847a48db3ed39d1b2eb22f6a2409a1e5a60337e9b34e5eead65f12b88e46426d2d8b6366db33eb926d277aa0b65611189868f06f6fcf897b4b7b3ff61676405e6d81da11fd8ad53410806853f7478d3173bdbf5e0f828d8b231b882fc99bd3c27ac24a208167ee631363ebef9d35ca32e44db13b967fcdf4073026030f86c757b137b6c2fe8e421437530332bc9dd6bf185532f14e1c879d30ac3cc8f6e5e08580e5745502f5135a38c4336f0a223e539a59c8bb4dc177cccff9974800f86c58ce92645d3d8705d0f825b84351dfd05a439458a10c6498354ee433e1e0bed562f538644881deb1805c03d1155079d465ee2135929d3391a6eb 19
private def n627 : Nat := nextQ n626 7099520828 0x15e0bfeb19b519951b8dcb6b4dbb3c0d725732ccfc9d56b097da71d3910b8f238dd6357f4e77547fe1360eaa023c68cf47c1dbd09faf3aeed75c726eed9b189083e7dd873770576fa903914ec291781b390f256a9f30c7cd547343ac1b72c8a10f57a2db0634e2728ef3f8cf75a1945d5ad839349b7cac5a6dc6fe241783906756abe2391537e63c4d2849b127eaf6ce3d9c68b1f04aa5139f247379b46056fa30b84b2140d86864b84869346ea8a8035b4b1efb6
private def w626 : Triple := fromJ n626 7099520828 0 0x30dfba87a0c4cf7ed610a26ed4305e97af8350280db39439a49b297375401d57497b55a46b5c01579a2c1ece7fd5b04c084f7f72261d3a5858ba9bc2ff4abbc351a85589d26294df8b6834a5dc14a06bbb4facad4b5d033b05b4644bfccc80127c8ed188763845bfb3ba03846108f6f9292720df76de2583c54908a641574cdc5e6dc562a9eb8dd3c2d50f0218a161284def3869766076be0e4382d0a06614fd8d512feb9d6966cf222c8dfd3b976a15b122117ec07c78328b84a2b20ddf459fbe96fbf45270247bb0862a2c10e962b3e0a30666d11df0ab657d0c633a7f08871ca10933597ccc8696ee0c44873b4bb9fa0cc735838eba600c0ea32218ae516265e4fbb6613278ce303cacfc0803a46df5dfdde7e65139bda8e106aecabddc4f83c6c0812b063194392e7c87c943c2aea972b216ab74ce2220ed7472f77ec9500856a9a014b27be232542ba7c348524ce12f6f92039ade402ed1e17ff41fb971ea1d54cce0535103aebdba441514cf37 32
private def n628 : Nat := nextQ n627 43140054860348 0x35a1c0709d41ad1517ccc4b99696bc73f51cb7edf62cf4442463f8e70d894315c294243a4a2af0041e3aabde317aea53355c15c4744251d7a81aec66c3b8e857ab40b573d5824a10638ba56d6eec1970f90ffbd62ac4b02699115fd2040b2105cf52118984329c214bd4cfc1d6254774f6016a39b93b86e372830140c5062dfbaf408bd5cb2f02eae2432347636fd8fe799597f4ec49fe7d25ba3571a09efd74c0a64dc61c004a0c8fe8967440b07c605
private def w627 : Triple := fromJ n627 43140054860348 4 0xec21cba04b24f37ca399c42150cc3d2d17c80863c5d0f0a5a3ab197dcd569f8c712d025a6c59cc1be7d8afea39352068ecf0af30ad7a0b26fe624bf1ffff991d84e65d46d02f309f3300630df8276c51b532f5d5b483c3468a01a4275fce1b134555592eeedc409eda6aa4d7e52ca6754871147a3bb0633fe74fecb4bad8f4d4e296d9fab519ab6722ceca048f2129e9ec7b468e8df79a541bf4857589816156dde337518c7e5720498ab958db12b34aa30c775374381704d6525f40956a00e7c4dd32df25bced6bcac957c21df13704b3d15b2e6cc73dccdde07890ae307648d1b2a3329cd88e69bcda92b644019573be6708ba7b27498d45b6b6506b3b360491932bdf5b734441ea7ba46cb5b8da0b2958b99a217a1cf803ffa3df99c4510381621bee879934427dd18714288eceb0a12efc655558ecda7638f5f5009442d096cfc4bd2a95a6ed7d85ba2ed3ef86c0e97d0b8095f0a0b982e370d32dbda99da53a8c21c7ec6dc93f2fbaf 45
private def n629 : Nat := nextQ n628 6257 0x34d8c9e662f62b51603e07f5097147c8e9310323a3eb560363dff00a77ac407d646b8c072c6b2c6b19a0fcf0c4a6f8c7af9df26be081eb5f31dd8daa84af6c51050ad0a447e4cf046d69e0a51174adcd8973bf1a7f9af5ec2232e051e9f36bfa0ec9be842554d5341c2359c103d166e63d7d87d5908590e46b990c31fad7c1484f4f6fb3a6ff0f9af20258551a707db7e47af79512281f66512396eed052af775c9109c4a57d3bec3bf74580c9a708f6c27d
private def w628 : Triple := fromJ n628 6257 0 0x126f0815eca5e2b2772ccbc797935c34cd8509c1536e6876616543ecfa88d331192006d5f9aa3c002270c8fc88af7b21970cabc9aa9a673f06ccd0816629e303cff08724073bb6c2d708530af88c8cebfb68f4f4d6be4375ccaf71c5fc728a37aef0eb2794c05e9af165d65333004c66cacd048d2640838dfd714b0d3eefe41738b34c8d74b7921683c1091083ad26ced7de94f798c050dea6b1df0fe58635b7add4f3b25ccf8f87e871d74977bcdf95601a34f908b6265b4f92c0e0909b96887cc56646f591015a8571bcadd686191f8282f519d7ea26df039d85d0f482f10c761784fdda6f7e813e04fe229d7fd96b80eec81756c1e248f7a5183198538519f69543e978b779e2548cfede2f2b33c45d488cdcd3221443dd24ea42ad9e72d5d995538c26ac0bd89a864845c0bf06f2e6b13fe0fe1be47ebecf8dd73ac9412a8b6921e2e83bcd5b6df07ccec04eb8dc98a1d22d715ef7af68e5418eca3bbbffdc0386172b6dd 12
private def n630 : Nat := nextQ n629 986142792445856 0x2ea0a716662b2dbdc3b4bfd928917c15940c5bc241bebb79c70cbeb23dd43799f56561fd64ef6672abe839f5e968ae7f651dd7d56cf0dc7fd93f6ffe1f1d442ef96aa9f99f6718c84cccb2ef06f4baf683f6abe1cf98f25cd34b316522516e0723abab75646b0d22992e345021eb2eba3691ecf399c1a7abe56e60975b33e894156dcab40bef31c656906180ab6cfa3a249bc0887ba8debcc55c415de963c748cc82d07b9cd38c35dae197f3c
private def w629 : Triple := fromJ n629 986142792445856 3 0x11c1c5297f76ec6d7b73cfd6e79025051e10b108ad4db8424fa48f507d6707235623c0dc02d9b8eedb43c5f0aac1fe35c3221e2ef1dd109446cf47bb2fb5b837a5fd188ccbbddd1b24496455840176a5dc662ba53bb75ffbca0aa0ed4819e600126c2d41143d0bf92f029b70f5e32cf79c0b5a8b11c07a21a89da0aa2446f5a7c22ccb10fa6b624691c47b0893d36f31db1ff919347bfdf3259abcd35aec7394e0e926c32ba4477477ec83656ebb37c064ac30d2f301cbaf130e4e379bc4bcb5c7dba72db54de37efa2391038dd91a64900a66590c81bee99f9f20d127e573e2da53b8233050868792ecdef8ab760c2c9bc9a43740a65b8638c88688788ff7e07e611b17aab93ff85ac637845a88f7c7c9aab69aea8d0bfae57b4e8f57274a317585aa34cb51c67a2c997b41d1ff7a34fea51a736728cf80501cb75f656b6cb89e279dd74beb55d301f6ad37cc6e0c5df8e1abb39082f46263c36198e0f5caabe950e75868 49
private def n631 : Nat := nextQ n630 1942195019589503 0xe13531fb643af47a6f4140deba991f66f227ae0addb1a6ac73161b72ed1800049d660eec1c607983a4f481b23d0ff6ce654e9755e778aa9dd0c564c548a28e81464a50a8ba97180648a55362cf1fb884f1d863a766784ee2440b6d180b12a0dde431c0e441557e72492557e55d1f7f6a2fec8428a4f8ad1b5af83a44c1d161a96547526ab6dadab1de277501e28a8c4f777df87803116e4f270c0a8a0ccb7c049bc0a13ab33d6071d7
private def w630 : Triple := fromJ n630 1942195019589503 1 0x1ca7a8ac62d1885f7e36cb7103929a3ed60dba3567e34f2849d7e354d148f98dd745d8adc1f027abf70cb7a9c9e017c6601cc16fabe34f390415a2d6d07dedd5c30c92364c1baed8830371e60fb01dde2269511dd90d6ec1f48862422f82619f7f5a9461ac76a7eb0d17b4d61f59f07fc9203dd4e956d9994e799087a1edb0bbfd0cb8d08607e988b7fb273461c395fe62ae5d736b03aaa31047846714c3bf1f7b15ee04e83aa473ade2b711ab3625871321eb218107cbbe0aa9de272afdc728fad721aa1598c21de2e62c9899f79ceba7933bb5ee1867146d1c4bd53fdb127be66d82e451c643f436ae63614636529dcbe1ec47fa389abc5f1d522d1bb45b4b5e24dbc98785c8b08b14fd6f8e6712785eac1cc8ea00bb800582fa0381eb32ec6f9fd01acd4b3e25ae6012bb44bad07e1db4cc3b5c25f199fbda2906c74f28a786c78970ee98b64d15a5a7fa1532de3f547b94a9727a4aa54c952ed03787b 50
private def n632 : Nat := nextQ n631 383564749 0x115eaa94414797bc1478329d413d0d4efad3c7e9a6052a76bc2032ae33b1bf2b2830a3e501863dea2c772e461cc8b52afd0efcfd63b164c0363cb493d5a4d2a728468bb3ffbbfc6a67078b6caed7bc449c10a4c4ad6f2bf271482bb399f5f3a638b52ef31e95b8dd3da06d3f2bd04ab11fd3fc0d0558153c17e584d4a5c1217b0b960c6fcd60d41f32cd5c396daf383fcb695a0c0a95d03b758f8afe457fce066b1f5f0f356765792a
private def w631 : Triple := fromJ n631 383564749 1 0x8dc48156669b969c96e864df1ee9087e769139103a60ad66f1a78897e8c142c70fd57be42f856ae433579a920925b73e420ca5129d0814367d0023b04ab4dfdaebdf08e84db51f49ebc3fc5e05863d4812dac3817363399745cdb541c5755379201778112cd9044f8d135ed2446833f1f166b73a76990d804d2f15d395fb81bb6c7394f6df78b2304a7bae25513aa227a9de61a45649a2cd248a2b2719c44d0bfb959b6957abec04b51c58f6456789d92df380cd0e47dabbe4d00fed62b6c0f1ac84760ea61ddba8d750932d98635fd6fdf68d28bf3d895d329029fa78feaed4d0e96fd8e829442489d2c90bce92909534d48540947b501a238653d5ac2ed71127aec4fc00f27fd43c803cff03ac9eade8138dcd99e98847c0d3b9c1414c9e31879382369e0a364c15893f8f1314587c1339f29048d231d59ab201bb7b90d6e51d657cef605337517b76386c0d25919b2d3932d8ca8ef8a6 28
private def n633 : Nat := nextQ n632 1463692 0x27a90f84d4ddd2d6fc46aff8b101b79bb28fd5800fbfdec9df88c283ba77241e734cc117b5932f749541756fdc9ff39d7312865c3be062e0674d1bbcb34c11c3eef4d5cb1760078652aca6b00818978cd1a186dc968c177bd0da5450bf994119cb97afad206a6d5374c1d11d55069fcf235cf958c2f54de0759357a56fb3a1761b9e83db59634ddcbb4215c403964368ab618d714602e704cab246773a8b49fb791b4074622fdbd8
private def w632 : Triple := fromJ n632 1463692 0 0x55fee4b7508507f88a01b742e37ac0823c4f171108cbead1cf70427630c866ca2fbe8b23fb99a0434ec726f44e287d4f67308a1e9bea0d050e9ee8a4f157d9a4e45589421ea935553db73c01c5d9c88788e03a9c8e48a9cd359119961851847c5bf75dac2c2579a203c8805723e8377422fbd7fc66edcbcd7fbc358bef7e124b1c1df22a5237a1a4a677c5559e9373b522ac66383d098ca7b0032f29d3ebc7494258af01b0bb16ab1aa1af8177e64f824c287f8e526a0605e6aa707cd69f4fa477c3b003c16e4af0c37adcfcaf0455f91051dcdcc91c4c7b521ae8189495128ad6ad69d16163f9cb9b073ef92e8de6259a3e8ee9cd693c15eb84c88364c3fc556a0c010c00eeb2405c597e89f6313f1518a04169f64994f6400ef57e7ea81b632031c0610b948db9824054f954039b88c78c5bea3991c96c41afbae784aceafe5d31c7daa6020ac51241a3e96d4d5146e64041aa 20
private def n634 : Nat := nextQ n633 41 0x925eb99fd74e6a761db3ab55a94be4f7821747d5a00249bf89979f63c3e2ca383e44d786c7dfafb7f7fcf650c48bf5f8cf18724bd0e99c9415109bcdf0f3fcc946dc52d9fd5c50caa8bb66a4afb24e8f9dfef56ab35331952219ad677d931124e4cc8b8d0e5ff55cc71ac6b28a6baf44bbdb30c4939ad0f5941a78148ed5ca16f394828fab0bdf1f4e7e3171dfd1636f2d2fb4f55e2b36c20019b2629a1cfdc67284eb9c0bef1a4f3
private def w633 : Triple := fromJ n633 41 0 0x3009389f4da096b951021f8e55b41656ba17f835e20bf08ded7fa0eff1084b4600a1b4564fca03b3284627640024c134a9d3b586541e2aa84924c5135a0b0c6f5c36d9c7027e375196d061dcf7cc683a6790085a98ab20628a6e20447da36dfd2c02371e8543f3e4bd38ef5b123dba5d56c04a8e5d631e3809918a2fc48f34d3d2eeee7ec4c116100b372d092d657ccf52c7024e6ad1f5fdbca854630ab693807a8cfa33c022c8446b2ecbfa18c63cda28a61cc9b59d56bf323d83ecaef8c848a184b736cecc4dfdb26ffadaa501cfeb2a0672e10ff282ed16e50f24972dfba8bdb12e3f42d8035bfee9e06efeeec4f751b280c676d61b50562e171ed496825cd541524ca50a8bb0fe6d9e7faad2762d5a475643a53e95785620f1665c7ed979f2ca4a9c6444054c6cb5a98025f2c03267cd2836fc4275a33564bacf40ae910698b69c880d530bc403d684cbe22697ebfa95 5
private def n635 : Nat := nextQ n634 84783343938 0x24009e101d5a723f8980803febcf9b8a3275b6137153f4e06fe73f4bf46cad9c49f9f5e343614cd0c463201d5bdd2aee063f33704acb8270e32ab43d2260d9e656ce8bc3a4038aa68d7a133c53611224a957a7e6608f32a8451b5f3a508529efedd31c0c6f62c6fa98466c92af5dbcabc18a8e293c2c939fc5799e66eba59cab992ec57c168d6febc247654b3aff7e8595779b263c78be774ae904d7fc5cadc924ffb805f
private def w634 : Triple := fromJ n634 84783343938 1 8000 36
private def n636 : Nat := nextQ n635 1947965884018 0xe1ffdad92f15c11ca057697c01a78cc2fd1b71f938e1b43b72ce4b825c6e4d244a7fc11c63d0a47af9e8f2d6ea894554b536ce0aef346615847def74204d873006c0cbaec97edaa85ca7258212b2080299bf2621450edea0509cb3b25dc8feacbfb3db83565c39b2b456af5a3791b49eff798f4714d9bcf147740f33b4a3d172cb69b2afe2861864ff9b517c1ba8b0b709b88f083c693a3516a7ffe244a4a7e38
private def w635 : Triple := fromJ n635 1947965884018 2 0x1ee033d75d88f8a48f4319dba6890c39d9bbd1a0529e4e610fcc011a8305e0cc26426a3c2b20c18f88487d4dd20b68e66dab848e4fc8a0e4e9a10911b6537ff1e0d155fc91d4b8d09e411c103a186cd8f9a0948817be320fe18487554cb1f28a762075207eacca45ba396d159d39e1d97f395cb118ad3e3a6c80d620ce14ce1af4c054e1346a6660dc259cad2e0cc93f88eec7804da9f057f4cbbd622098d7f0b166ecfdae86e32f8e14de4314da7afcfb18a425f6dceffdb9413ea086e35050b5822b6b5bbe629a251ffcb69b2aa4393549f1a10a859bdb585c2dd7e81a22a49f20a1efe4398e9d8ca759253389983801fcdd76e524522fbb09b0d88495fa56c0555260e7158b6f26bd8a982931b2320e7e0df9a228627de0f17f46cfd7833d17a4995e23874a7a3f541a4d4188546affb1475fd8fd4132a2619fb86f51aea1d5914d2d84206389925496303e 40
private def n637 : Nat := nextQ n636 31957388 0x8a920f5721f0140636407079964fdace7a598df9427d3757e7de4bd4cf5d7ff7423df3b0f1ed26ec81df913ee9f2260fe8e9ac49756ea522e3f9217fc850d62a201d389014fb67ce3d6c489f1f1dc1b60f0b80f32efc58a2433707f3ea6eff14691924ad1f1d630c93db1ea94ed4c1323f63f28c3f11e7047537da6429794d351995718ade498e4b8916d90989be339a5fd9f1bf3ae0a0491505cf09e82e58752c
private def w636 : Triple := fromJ n636 31957388 0 (n636 - 32768) 24
private def n638 : Nat := nextQ n637 6552607 0x1ef0df4ab4f7b1a9ba90895791db70ea02a459419a73750017ff1bb2f202e8ab9c7ae082f9514864f28529d61f374db57454f9233156d5eee73207b34092f3b6023ba697ed0839f4c32325687a7b582ac15fcd77a28f08ad324e6642a5d21fe475af0ff242d28997465f3a73f781a2e4b945cc5e32786d5996cd42946c01834f9c72c06d80e7491fd86751ecdd364c0b912dc4a6e01d450dbd1e9fdede7ec4a7
private def w637 : Triple := fromJ n637 6552607 0 0x4242a596594ef62983ceaa50c138614e01799b5c5a7db524a827e161a56d09afe04b12371a303b08727b6c1852f196a2e2bb412b2583770f0f77d9b25dda8346194995e8bdf45a078256078f48fb7d597cae7b04da5926546adfe7fe667ce61a572b1738f28114936676ee486f6183b4e26bc40bff11ed1e9944b1c3979aa33d4bbf3b18af0468d267608f292a818bd832242ece8ae00a8a17862f64fd5d6e4420b056a04b31c097aeff37b94c937bc0fa98ccdaa3f2b9cf9ecb3fe6b77a55fbf744d5bbec74a55d8aeb977798cb4df8614215db57080e3dbb7d2c4e603e9a300ae32aece2efd2b4707652fee8bc9d2d578357043a740941206a8987392ba83f4d19618fffd8caf31ae4b380fc55241c8a66e510f16fed224cc01e4643ccd71ff92f3d2c526a45102989ef047aa677b5391d91c6f3a4e981cd65445bfc86308f3cbba34f6 22
private def n639 : Nat := nextQ n638 474 0xa6eda1c695ae155daaec08e34d8d74e7ab05cfc84f3221293c609c8defb70412d8824bfbb4f9d2b7733db7daa69cf67462658d93c8220aa08812b42c3f8e9c7b043d1dc71af2333288d84be4bb7a8e2749e3bbd412ad5191fd9dc7956447aa3b71f37f83ef1bf9c88b1df72d5f36a2a103e62a5de026252d3b3641c6dde3b7a79339af7e9656ce4e610af71addb9733fdbd72e820f68be34c5b8717317c7d6f4
private def w638 : Triple := fromJ n638 474 1 0x515eaf97b40a201159753f6b79a05f88bc4530ed103e6210472072a41703d4f5a4ce97729b5da4a169e1f918af4a8862a73da28b3b45f1e9d413053d2735b819a2f62477c6b23c5fcb7811f5a745c92a5cc60a6ab42c715ef1207e2a7a8a5fd538b60c7204898b7c7b4eb8a35b59abe11ebbce9fd66da016c0bbfd6aa2a7cc27509f1cc700b5258b59fac7f3608b82bb0109d1a7db0d17b0901dcd63403edaa312f1d153ce9d8d8f0a4e7333de3bba7431b66d55f1bd41895cd4e7e94f6486545efeee0ee8ebf3e8ba2494dfbd7bd5db5c2b4acc78e9889f63be6a9c2e86df6e6baa37d26ab6712b69023e63c536e06969f58cf914dd5146224c1e1a7eaeacde4ab4c9c444b77935912f2ca52437d4b83da32d7187e516d5fddf2d7cc792bd3f6ed2488dbf5260f35bf64f9fc05e6d2a606c8101a9fb09893a2a7b9d0691044690c 8
private def n640 : Nat := nextQ n639 25371515745180 0x349e95af1565d8e487a8d8dd1d0f0fae2f67493ef1e4de5a56fe6aefb28a3a41fae937bb25a817bf2ada0f7802731ed193800a52bfaa31265983477020c98c2c06178db060e9dc279ed1f26f759d64777e63b711b33d3d0162650986b69f116665f6e2a60d3ceeffa15f7189f8c527d8f8cb708b8ce15f95a2cfe9a853308aa8c6bda3ad938f0b100111c6c0aecf963bbba4c8bc1f7bfe18fc51cb
private def w639 : Triple := fromJ n639 25371515745180 1 0xa143c93d50ced3d5fab1f5417bb565c846870d709969876693c2fac11571b2d287a6a8ae2ef3f7c8c8503876f338f2444c39984df80b70ca48a156731772f5554cfb82f86b5bc58570f59759b3c144057d2ec7a965fbcabac2ff9feae0cedc31bcfe433c12dcb56197f0eba732a6de8e1d60f66c6431d38b622a4b634886d075e2d26ea646fc9a38b81d32b29daf3a9e10d6af240edbf5a1ee7662b93a2eea7007a640978c446509967bb2ce73923d2e2ba0c5f733ee6d2008771be44a2ad9904cfae58a7c1093dea4ba560ca477b828c5502f88e0cedeef2aea51265275fa36f4e4cb891fe38e1268704a14237bf443e5e5c18fe1e8824e17635c2223446519a21c04387c5903ed6037aec1b4948c56f3e3973dbc1e982f8311890814027e3973261eea9253b0d1fd4195e8c70bdb821122cf242e993b75e034f6e15d7de376d 44
private def n641 : Nat := nextQ n640 386 0x121686948532b4f8078426df820e6196529613121898b4ec1370f0f09a11c238b6325abeb92b6fc86cc45e9279800f3d929e874e3a6cca331dc4f5de58c81d765365a8bac573d1ff17f4687a718ba77c738d5101a7788a59500ba6a925ff283882d782abd2221a1d4d100831c72e4ccea3d0a6053e13ec1662c08f0b30badadaf33747c5320ed09ca9b6935645da404c91300942f72dde8588cbf8ed2a
private def w640 : Triple := fromJ n640 386 0 0x56d22e5d952595f94c12e22c7e5c1714bd2a689ebd7f1b4d360909d981f37372e3c19f299d80504f5bfc8c5aabcfc0aa43188130afac232c53fccfbcc3404ad65f618afdb144d04efc11e6867b5eb29620bef2c4dc8dcb367efd57949cd877c8941efcab067fda2c3e31acfed1b4aa4186dce4e48a857c5dc3a59fe899fc07fa56fd120cd6f826d2c5de479824998fec7e6fd8bcc4c0c18d938078dd36a290f52e6eb936a50bbc06eb33adac0ce30b598d5947d260919a1cf0b1663e48454db1a8be12bc77e19c15ed34149e5439d69893738b2a0f3bb134a0545dcbd07f8cf60f8eae52e69b93c7a9cb04e92683e34eadf8e13ee50d1702fa884b86b8113eb80839d2eb372b8393a9a4bf624f473ae851ca89a6ed9dfedfb0a66b33071c9244eca313b08f01b1c13733c43fe1a2bf43c43b3dbe2bdd3201e8aa35 8
private def n642 : Nat := nextQ n641 547073829868138443934 0x70eb677937fb065ca0ce9cddd2dc560aad7dc89bc97e15e4f9652480717f642ab85c2d9126d6639a27a46e47b5720fe917eb631625fba1dd1a0431d154f4d5e56f4d6fa721d4ef97f60d98cb39728ebe0d9bd83809f90a5db0affc552164d720516e93c9931fefd21fec1365be4fa19d182d3fb7e9c224a0bafa7cc30ad4739a4faf558f96b949593ec129123cf19fdd385784946
private def w641 : Triple := fromJ n641 547073829868138443934 2 0xd5df1906395d6768812620051b0c1bfd4569445e0d924bc40da1f014661d83b4d944e58167b24377c24958b0a62064afa6c65b9e620511dc9a17101ee193259501283b3c91635c2be31157c2d4991e35a96d564fc9b6657ad16b86366e931dd333086ec1f0d4cb0cc78031349b3508d8200a8d6970f5572b574336f39bbd020150f5e9eddae22bef03a3daa6af48c394c7ab49c0ad0af36d2900370ded85d501fb4b643cb16439c5b56d6f0c48759d1a86e1d2794d9db570412314a9724397c547ca78da9af5548a03937359da0770fa2d40379589f8d4e1b6d93a0daf9ef64dfbbdb79ed2a43a191ab13de9df1f1c0e7a396ac57948808f8289db055d247f271986942e0823b4f691b09fff4fbe3bf1e32439173fb86255056dd833814815dc9a44fc3f08fbf32767f2fa36cb2abc84f61db42850f3ed1527f 68
private def n643 : Nat := nextQ n642 8 0x54c5ca174e8dd92b05112900925f977f91bab500060e18699cf238753678da87ab26cb960008cd3e240564c33f3e4684fee75feabc84012994733d946c5afa8ce020e5fd0f10efdfc720edf335957b5e1f988bddfa944577223a347dacd5d76f1c7f97c3b69631b22ada452845725ce1226dd545721b709c768a93165b1a18a8f2d27dca37a13cd841693335f2523e1ad709adbe98c4032
private def w642 : Triple := fromJ n642 8 0 0x3f1b850dde52bcbfde1c60a99a1c5b74f792af5856bfeb84a89d84a93c0c7c53ad94fefdae3ffd1f2052f62f5f8dd7e3cff73cd403545ba08b838490c481c15cac94478f061b6f4a2f0c2f89073bfbd35647bd475ee786557550fb9110e95292ecd80f8ffdcd1ada4f9f8bf4d505d473c5e646fd9bfcc116dcd9dad59abe235690896dbc0b837f7cbbd12b8b3dd23c0839a54233dcc72907221914f07530ebb9cd5ebe7df9c5b0f19d04d3a1b26bf696b73812e269aa87ba53b479918f976bceb7e5df9ab0aeef19af31adb08c2b7b8715297b276b7d57291e77be806738196bf53056818ddf6b713d92a3be4dff06293ff195c309e9b12da077916fe15276140dfc18ec526716e05a8e62ff3635fb9a52b58487a7d7423cb8fe697e3be02e62a04e4d73c50c34a88f71d28ad5e87b6cd5 3
private def n644 : Nat := nextQ n643 5050129733662244 0x69104b83d073992f4ca591cdf9e0591fb2546f0d530b35974b327404e21a8b5ef2698bf3e63504c562cad28af9ef3bdeb20fe04a32c2c60d2e31a70c74d9b106e968ae6be2903eaeeedb490e08fd8f96cbcaebedbc7e571ea9aaa18f56f7305dcde78c4793a588d3209b1214d3e1db653234e2e5bc96c102dc43c57d7b990d44dd2e37ec2a3f7cc3eae3635fa056bf9dc4d
private def w643 : Triple := fromJ n643 5050129733662244 0 0x23658f8a620b549b7014b2e0dca75da617ac9e1956534198eae40d22519fc9d802d02786c6f91af5ba60ed046142662a521d7ff582f1f65deb7b7b519d0157fe2e47dcab17580b5df3c31098552989bf176d23d9b7b57f8ace7c55f7eca4378eafff9eed460cbb13cade8606294a8a21aebf4d76599aaf44b02b4b4593b0c49ed14f05a16f04973e2d0af4c6c54b0dc61856cd6e1cdb1f46b825f27698aa369ae53b5f4d838dba6c6df6c0e40e2c5129aaebd2e72b682ea1559630c504388f52dbcc00bcba9712e486e96d4c331f15c00833883a211efa8fc8d6ed39a82341e01e68b2e44d7f5c9d5118f1dc9b1df31eac401b6d39e4f66b385cc6a46a3d9020761f012c401efe88e35e6b76ef2f6fd9e3431510bda7d259c0365df59c8e16e12ca2e33fd3b97c6efab13d7cc6f65b6310 52
private def n645 : Nat := nextQ n644 53644294885644 0x1d774d0d5e3e5d8cc11093094b617140cfcde1b1ed3b289c7b84e09f471df5d7043403e6cc0b53ea14c001835f3557a3b954b4452edbce05fe776d0f4789cad3b537a332ac12d7fac6a9f42f27c9eac9756b80d8c917ff0773a9b5c91cd1b95aba468108922024b41ca8cc25847df042a7db9df72e148c9f0dbe9ec1e1b917bbeab6713e63b533977d8fc836621f900c
private def w644 : Triple := fromAB n644 53644294885644 1 0 1 45
private def n646 : Nat := nextQ n645 25897410120137 0x21006a0cf89a4d86d061f322e31102f1c32334cc3c75f76d7f6504134e18048dcc75b15eaa25f6f05d595afda042746f6b7039c6a4ca015413a05a1fb3974dcf3fa301879ba5196d85934a8ffe9c43dbefe11152c128c04e5ffdfa8f2eda4e33643876616a2e62c6374541fd75ed0c53e782eab0d29663f26eef3da42738c9a34b00c3a2b4b40eb7e53603582b
private def w645 : Triple := fromJ n645 25897410120137 1 0x16cc0fb9de5890daa62036e60439363bbca3a2db334e3059c70ae833b07d144b80a252024684b2e31298a4d2936b0daec3dc8726f903fc7472c366314de2e316bc6dcdd7491988d20743162beaeb6c20b2685e7d2a1c8f18d93f886dc053a4c337f4d6196d9ca93fffc0e7b3c237f9d1d6db8ac4d364ce13f555f5d27adb19b8b4f60a6898e4b3ab9ce5dc200aed8d24297c800aeb9f16d0faefb034bc56870ec0b6458050c78371e9cd123e8f9834dcac9e5030da23e170b0c21371c340090f833976242736b46961579c050038426bf2cf66b9aee5d0c56adce33f1ea0a6a6ddce5400ed7219010c72164ef7ea91a69865ed9cf0ad2b0bcc6dcbefaa55f0c3cd00e7513dc90479bfadd003e645da7fba8402395eac7450d0132b71082392adf7bd075ce 44
private def n647 : Nat := nextQ n646 1397494 0x2c3fd01fefb749f968160ab81b4c6cb08e34fc6f2706dc4b6755628d07253b873cfde33e7e55b27ce50f335ea9c1acd179ad861dbb3bd631de1f30cd996571946342eb9d4ac000cb5dd685143933c4764f06f11ba42e4c5dda74275855701be9868324f023a4855070e502e82731c2eaafa4346224c344c12d94fbb048ff52429c4380726676c0d6c4dc5b8e93f
private def w646 : Triple := fromJ n646 1397494 0 0x57160f3f82184edb0758c709cbe19144acaa1e5108979ba421fc122c7e62f84e538e11215e333683a531f49f8bff3b58679f61a12c9a4e683baa13c8cbf51628425da47786776e382bb8f10561ec47d7d8d29c42f0485554cf3d785ac6a12a587ac75443d234fe2c1d4eae18c2afaf32525747e8b9ae854cad71cb6fd9ed6af2b296374a029006467297cc8c40df898346c6ec7317b53666b05dce1ccaa862bf3c679fdbe8d6fc26b8d36617bbee6d676d4f0ecace3167779070f34594fbca5488fd6a14e0e81841c8084e0db146a3f836c0699111db863268d48853ce25718bfa12e23b6a305ab31744c36e52c0aed3afcf2b04a77a7fb52b11eab3e9f8da9a062c57488ea3d9f096af1b32e06d347d1fa14091b82180d7ce982f2f11c365 20
private def n648 : Nat := nextQ n647 40070 0x4da13cd36b5d37a4fd29cd9d0e2c63accd598c0b07f1f339663121d2915eaf727b31820892f81d838fea691f84437970af6c976184c89099e1c631c9b8a0a40b77ede96e8ed4d646630a3aa26c25d739e1a7c9f74331fb81246d96b951bb322ae7aef133c23be08c3b49f604ea5f83bbee5db4bea98b1ac9264f9238a14a3ace34b14b0bf00170b1032aec8f2
private def w647 : Triple := fromJ n647 40070 2 0x6043c1afb88aee5de91c8be9e0ba4d04ec4069ca943cdbe5f36b1d712c62082fe8d7d83731349959374df23df86d5acc42a5177b9130e3597d34fd50866090829634652e973dca56a425791628142228396d048bf77003dbcfe1507c87d39487da01fcc0567f2afc03877810f5cf69ac0a170755da8172adb3f7a914c8935b6edf96619a4d1cd02afd96a61ee40084810317b3a3a2ce3111353ae58d5edd84365486f7a12bf6ae3f5a03fc814c3b6fe26fa191d016cf2093cae32423124e473d02375648eb009317c2aba366b0306499008103d54390df66a363475aa4c474b56f9604416e0741c73fbecd874fb9955499152ba09efdea70c4a499980e664cf6d3b4dd4bd9066ea0b2cda1baa1e42a6deaf9ade709f0c642947ea9fda 15
private def n649 : Nat := nextQ n648 259597588 0xf71c6a0faae70566007b41a380a74cb51d3f2e00e9274f032588e313687f372b809cf87969056dca3384359f70fb8743b8d0144bd70faf1de06390582d7014a7eca672812eaa5e73aa1b930cb82f96294bac321fa45b0497be5aab0bc9a7c3eed9c5060b198d7642ad1c1786c90c5620011678086cf14cf73ad9ed2d10aafddaa86a3cbb7fcf58b7cb4e
private def w648 : Triple := fromJ n648 259597588 1 0x4a3e6b1efd1eb516fe37f81219823da761e46c1026c3f71eeec9eb9575bbbae70b6c78b8c03e54146eb98304a5072a0eacf90475abf7ce8a25a8b3932d53c0849d95d6243c809f8b7c5f12bfe13a27aea3eb5684ba9983affebf499516f241b4c26a4453b98fe443fce4f4dc3a7c87668db37b6a1ab0ad7976032fd0f10547c23dcbd276b8a4df37e8e4f247debcf2533dd9bff751d84a5e0b2f31342aa2e2cfdfb72672ccf670b9b1bc8fee058211246bb8938411accac2e68a02ac839eed7914e38f314f88e41f8d865f82c1e929fcb98cef0b3e230a87608d74c8309545177573b2b5bcc06b1b1b5d894f65ad29b8c615f2209c602bdb7f10056744d76a0e9773d4f6c135d3b23e0266b3753c05f0406386adb350bf75542d3 27
private def n650 : Nat := nextQ n649 49684511 0x2a30647c442fcaacffcfb64f12a1902c839789caa5e10f9a92a35bede1124ccca5c62f1ea12bc3ab7502c1f135c116a71840541ca2bea90a4aa4ad5ae939c187d7e944278f9d3209dca841c251aaf66ca77ae79d188e397ceaff61fd6efe8a16280d7bf54ee94bcda2bb690d0a1f3a5d248fb6186fd9a8187f9facef8cf1809e7e8b6ffc97870ea41
private def w649 : Triple := fromJ n649 49684511 4 0x5b77d0b8f50b41ba672f4393377a83f26ebeaff404804e7b878c29f90d0c2035cb88fc89362318337bc29776becd8701db16cafae2114d39c0be001f3f8a2f6ea1302d1f6a99c9ef4adb258ef6b92e95727f8c90e977ea5552e01d024d953e9684dd85ab96ddfa837025c555d6a37502db5012ad8450bc9c2726dfe4065e3bdf442468a9a286a5b7499cf8e23e308c75cc2000ededada865f9bd44280c1fd22771576224809f401d5e156e6e48737a842491292010b3db602049a303d80c721b377a941a2649da41e717714d42adc45e60deacfce5efeb661c4c6e594b6978ad5da6fb485057db866aa681f9f5d468c27b1987dc6f87f80cd025f439804463f3903ac0cbeea1e6639bd51c2ab9f2b7bdf9c53969a9c990 25
private def n651 : Nat := nextQ n650 239904 0xb9c833ac0481c66e5b20474e7a1c8f66eb6aa74e4d7f911e889b0813d1b3d65da452fea78bb59dc2ed87baccb384968c2890c0a8faeb9347533af316e3c71c0867579e73cfd1a28570047f50df55869705170dab49d11f8ba75766652cb58a08364637d2ab5d6d3ef2e2cc6a794f77ba90c302ab26a15e7b2c983c4e415950c5993f271524d643e4
private def w650 : Triple := fromJ n650 239904 0 0x1f91e04109f34d9a5e95eb4fdef3590e8674098ccb060ca59f6bc74fc7e30a48228792f00a939f27e0298e32e5743f38df50f3f5a53b14e1155f15688eaa3813eecd26397a5490044f55f1b5ff54b9f300f07a4f3b1a9d9b85af1a9991714b236bad55e204ed5e9994081b16d2ca7d90e9039f44f46f81b054060690ef4678fb79bf41404e0c5bd9235d7bf0d228775d58f19a76bbba534cddf4e7dd92c58a73cf45c6c2b27d333794e6461d69209b6a42aacd5e3b223a8428c85de002820235fcd0dec85531415d55bff525829a593b6801903debe2154ef4959eb2ee412529f2f55cf69fc73d9e3e0c3fd9b3a2d6818884731dbef7db631b7be2e79122c7b3d7087ae097463c63864b8466c2096db5da67ab45 17
private def n652 : Nat := nextQ n651 456296 0x2edd3409f90c0d40e25be17279099f81a1527186dfd535e4ff5d6987e65044cd8b4a0fc2ddd12ecdc404bfdb236ccdb9e53852fb5dd1bb0f245a2e7625cc88c1bf4b72df6a16425bf95764a84e6608d70a6336759ff987c56dfaae76642b1cf3bdabcd0256cc680d02010fdf66b8b045e78d52ef7ceb2fe9fa7fd225279bfe57b30ffc73d83556
private def w651 : Triple := fromJ n651 456296 1 0xa1ccdc8574dcbe5968ab97ca9e9d4e6f73bb410b460598b955053cc14214a95441afaccfd1c7b3f38a09406c5b28a241ddec9c47fffbd14bb8b807ef3f3ef724981908e516d815af8a5a3fe15a03983117903e9c37f2c5d35adafa62f89d11c4aab302b8b9d86f17571d51949f1ee05a51387b702e8b5f7e937151a6e7634764013f36fd04cedad35a727372d53975b637aa7051f54243e241b2d175811dc8857d75e0cafd38acc173cbf4756c930e5919b08cea705ca401234b23b25aafd9711b7572b6a11d1e37eac019ab972f1873eb22079a52494bc2ddee423f55d4eec91f33560a7cf8e84af7008036c4a93f48d0bd9e1485ae5ef2c89f7131ce914de3881034cc64626bd7513a042763b5cf2b41e 18
private def n653 : Nat := nextQ n652 5128982 0xf20f64dcc9896f98d6b8831edd8b837016667c9f6701e33bf9727d2a316a0c8e9f7ca4ecf34e6d40cf8b7b02e30677f74923fe83ba53484759aca0ba97ff059fa13b0c8fdb32777d52bfe6803ddc0deeb5ea14217f62fd6c4d0e9ae678b940b6c17d915204105e89bbb4c69bc1bbc534e7373b1bd4a947960b32523c608f0d93a7b19da55d
private def w652 : Triple := fromJ n652 5128982 4 0x364be8e50b48f02393ebc464bd721a33294b57c079276677eb0156de1544f353818918a22fab8950840fff86aa976b71fbe9de1a8d0f81f8414a8751a8340a3f4df7083361670481da3578373d33b91304f575ab3b4597ec45581381ce49b5a076fdf0c1cf683b81a9f9829eef393ccfccbc9f0d5125a70917e67e170d124b8969e0bef1703fa0d4b43faab4fea86eb8ebda1a0c1bec0b1735fb872d7ced9011cf2aeed88c6d4b407a3e272bdb48819e26ed68a578d16c98956470539bca78f2d485cf1dcf96b7a421ff85170bbd6008486fb6bd60c7baa2ca2db5abe7064d8dc37bc446ca44051107047e372ae42850b1b076d0cd5278f80ee9b828676a45860da53f22dd0fd3bfba7658262813f44 22
private def n654 : Nat := nextQ n653 44475891588 0x3cf47ccd62de88bf676a405100ac326758bf8292d5130898a467d62a436b42ca7eb9601c182b5826bb9f07369b64c627024ef1a3f570db6faa38ed71d9049585f3d7333d899f681b4ae7dfbb549c30f86cdc718926c8475f2cd3d5c2a8a8cda2eec0c135004d883a261236112bf68e189e61852b28b2fd07f8446f26541c4fcc839a
private def w653 : Triple := fromAB n653 44475891588 1 0 1 35
private def n655 : Nat := nextQ n654 23709326 0x15ab566ce9581b1ddfd56a85ffb7e996b02bcf93131ee9e4150577e4053a436963e66ea4470f7f5b8bcee37da22c9280870b1a949b0f427e40df53e6c984d9dce747a91e0ab54c6ba690fd0559227fc74e29b2a1c71977549dc7a06fb38ec8e525295d5088a11264e499540a0db3ddbe96252c99261a7110df9fcc0cf7dc14e4516
private def w654 : Triple := fromJ n654 23709326 1 0x996cc865de1198ef3fc28106d3bc49745640d3fbc3636a310b8c6dc3908b6e5e41b46470f61e2cb62c641036eac58e1f2883932007fbd6d84a78e1ccd385e3a0fa87fa9c77e5c76b00fa80bf605645122370363933f000314d4f4adc46397babca7d4c6d9194546a5b78b3b509deeb8092b0c2f4db94a6a478b0c8cc2cc627c74ae4a3a46a27a01a6949136b7d5ff6e92fe766129a31cfe9e6b0646a2c8f5fa7cf6e8bfe99d754d40eb2f4427dd1596b9b52bdb9065f5094369cf352de19b11e65df687c53bf108abadd447daddb4feece03ded636650d1b53f13e24dbc6697c9dd8155d99b2d2bd460013705524573f7cafca2019000d536353d8c961eb958135f39dc392c95ca0 24
private def n656 : Nat := nextQ n655 17900 0xf69bb7be929e25537903d4fb25399922bb9e37d1dbe60b94504698c4dc1be99e21171c3950f2cb1298e8c3815b6b57b7f1eef04018e10f0520abb8ffbb92e097818adce6f24c938e7dee791750a10299fbbfdbfd86293d4bee3ff34c9f601051b9322df41de5d7efc566f9893ab16c9ed0f879e58e837ae2d2a5f9e968bc46911c
private def w655 : Triple := fromJ n655 17900 0 0x33a673f4a55b3d5cf3ef43222d575726d1a695a91837ee83d39be2ab6e8c1312133ac20c95270dbb6151bbc2ba7a4b22c6be86fff003446a398a4390407b00e50e3f4772f3e08070b2980c4e467fd23129c825a19913a7ea0150b0b61fb54d5f5be98e945c37b0bd57219aed82294af6bbc053633220cef1741729c5b0ed7a966efcffce170a0410e161cbf3f9b4c0f9ac809563ca72464b4077c74ffc532b036acf5975da0f6d7f448736c6d39df9686a1f42dff5acb72a328632a906d1963af6e7dd6b92f6d78e00d44fb0afd4f6c96705d9cf14ca99d77bd59fa3cfc46d3a08aa1d60e4db126056c92fdce12411ac64708fd313cd0d9c378e542c9110bb1dd1be8bcb6d 14
private def n657 : Nat := nextQ n656 693570650 0x1a122f3017802bace440207cf8c04ab36b9b09b69bfd58fd3552e6dfce2cbb7e5382840329f271980e63ec648b92385e3836a1f096b945c92a639cd1edae6bb92ef3709edbece81c23b873e148e02f3b71856b6a47d4d170bc66abdfe36343e33fcbc66eaa3a69506f473caf8fdafa0a7ff828aa6634bcd127fb0a466fe6f
private def w656 : Triple := fromJ n656 693570650 0 0x3f0da6f05fb838a0b841d940978fddaee3070bcaf52876e3f0ebceadc056236d493775f16c586c1f174e813d8caad661a87199dfe3735d76d41094a3445bc272796887afeca42468d9a9e1dbc34c1fcf1ce29e828a05647e0cb8023f12a64bb70e06dfa3dc045fda78724499d33f5d1ac376c82fd94540e3cd3e2c1fa045f5b5e153acb3c78723235825740a71bda9c2e610b3e707beff12ff4d41e37cf704dd9bf052f4a684e77dfad80a396f29952206f47a7750fe8eb42563a0e9fbee51c27bdccdc80faf320876a36dc46f5cb89429a6e12ef95fd80f62408654ee67f83bc977a227622f7b532cd0133a078aa40b7ee02c1fec22a3165d4774368c9cc2a42f19865 29
private def n658 : Nat := nextQ n657 8650 0x9820e63358e377f6f45e3a20614b7e2abeaf6547f092a2a1eaa56334444c7d03dd6b7e544c11c623692e97302642658eed316315690f9976ee6940de7abd37df93bb9de86f48f611bce4a9a150de6c400ef7236717a6f241f48b15967253d7a8d8c0374b06ec6ed00bd97a9884d54e45f94ce705f572c029d0dfe1dce5821
private def w657 : Triple := fromJ n657 8650 0 0xf550e62c47b2a8e61eb0aa47ae5dc6ade0e87c72d3ee31442b4c8ad55d2eed5a6decb95c28e9ddc61251611edc46d459c710e27b57638383b2a93ff0139e2d77ee57fa14811b34b0fe308388c0c6734138ae65054375e7ffef3bc3fd15c2f6b85bab05e02bb8882ab5078c4b553b0796e09e674ea075d1830b0a3fd946542f153c66a1ee3cbacd9be4b5acf19656aff534db3dc6fd08f8c56a6df4719f677cbf58539ba9edb8d430872961e037b60919db7f37c3aebd9815ac778491754d7888291069bcd63d59d76f098fd284a14e3f74170708c8e022da9e62a89ea27e6cf984212974e31f4e8c10f7d96f5a637d1885179de6a4530a0ea40ed2290c3b5a4 13
private def n659 : Nat := nextQ n658 21622970 0x18c6d64b0b269079fc6500609fb3778e26edf9b633b80876314c10f62a4e7126b0c9699148c25f6b8effcc6dd018d38bdc17daa026cb9760dddeb071b1e84698c955f8fccbe6913f41c0ae208bf3968816d8cd22345dfc310e7baca76048d28a791e16ec36189ad339ae22235ea6e180b03ba45dbce0cd932323cb7e5
private def w658 : Triple := fromJ n658 21622970 1 0x20c50adcc3a5c9e24dbaefa0832a2fa420094cfad979543cac11c4866585e9ea617536a8b7b88b5547d0a82b5c3bef8dbb79b4ef23c8a602c948aa2e30ffe0a9fb8c7fa81d34e50f5e855b2807cd836c5386a0ce911ce4b1910d66a5064475433727c8e3944fc490d41a91ff4e0ab9802f0e289375908a808e3984a2dcb4ed63ddd14e87a2de89c3cc8ac4a4c4267845d8583ad8976a238e27c1e23e382c079cedef1e6abb3af99b2978c6392546753dd2fb4ddd06675c6bc608eddd58369a7a6fe5ec9a979a4791e3ee6a2198b463d2bc4542e5de4b0be65617d4d924e1494d7ffc1d4674e8046d885c93de3942a40d5365d23102d058debac0ab64eb69 24
private def n660 : Nat := nextQ n659 124842512 0x6847b832c7ddd4f2464d103f7e27c07d1fe851832a95d648234852658d818ef45301e745847b26a4d771bba76ffb20846ec15240dc40c0283a03e0302ca920c7abec2a0e41f8726d863ca6a6e89c2b37713ff39e2e0c9b5120b95e8597c3808869074321695fbddd86e546e94e14fa96de91da192281988c87b82
private def w659 : Triple := fromJ n659 124842512 0 0x3da60d8124c8f2f6276e268bb5b98921a8b77218bf3a5d99487bac3b3b500897931491301684fd34746a45630796ce9a25fcf256e501aeaad1ec4aaabd2903e9efc416b1b8a7148353d505863d8b7303cea1c3172adc8172fa4dd2111250504c12ac67094a2526ac8a44427b2798ab3d87794f5f00c7e618afed7bee010e56645e37f7a820a69fb360f77ebce92a335376a1cd045935353e68ea1a1e09699375dc56916c4ad50f803181831493892d3520a2477891e5240ac3f76dd652698ef74ba80b3cdbe63dbdf63b3d62a447a161f0b9b685e92628d4436d04276e6a1762525768ea938a1ffc0654a23468190abb472acca1bb6ca4db6b98bf 26
private def n661 : Nat := nextQ n660 27032234222122748496 0x235b9d23e383ac67fe556d817cf979a65426b9853c11939bc290ba9a0e4d68cbe1637850d0be4194164aa257947b009e7c86e5f1fc142896deb1133db7814143875fb8763309355aaa014bb8ad049fbf4ebb21d6b7e5f35b6536b7b45c8e4cc258cb17b29465e731ccbd591b53ad52691c5f90ac
private def w660 : Triple := fromJ n660 27032234222122748496 0 0x91d2f45503c2c731920b9678295950b45c216dbaa689ffc763c34a37fe1c70efeb5973afa1de57444c0bf2c18af6ce616856d4ca34723ff41b3cfe82d7ae0238ffc3967ed5d99bf9c778ca655814e7bc8dea44fdd8221993ad37f160b635cce2c6022c4259057ebe1a4e216a0db307f2a2975689fe6da8fa670f0b5ddd694899f570f9cde04d43d856b12b5d126cc62f9136853d1a9940f77fe0783ddee5fc73d6fd6c245ba32517a35ad17450063300063e0504a234d28596b8b5f5096a48659f37fb1cc1eaaab24fcf986fbb5db15398c1b8b3ea8a0a34e518bcf02b981b3d80d70b448ed7e4d094f35ee6ba8949ca4bfecb55bc96185 64
private def n662 : Nat := nextQ n661 251785768 0x1074006083b4cefd5e945adf07df307b1fde55d17d08bdf7481ca48dfcd5ff4efc71a8d9484c3e98569321cdd5366f2b252fe3ef808984deae507de9277fb3d3088708fd0134a3661a9d469d56230d476a8a7cacb6b104540b168b9ee9511a757f2e416d333a789645175b1094166ea77d221c7b48
private def w661 : Triple := fromJ n661 251785768 0 0xdb106bb43cb0c83f293acee9264349be5545b2a4d2ad946ffcc68ecb174985c6ef610e50e224960e1a6104de6c9042f14f7c4bbb7c5a392fa5163d22b2779f14870f83a9d51652c0693bb97220a2aaed8597dc22f29385a3a0214d1360a507f64d321c080cf7214ba05ec591c49037a23911ccb8efb822d77799404362a5f0ac89b71d6024af0f20f7ddbfe0e1f895e4cadb5e48facc3ec0ed630967fa7ee73b67393e85abe489232098aca71afcccdf8b7e38b172efec3660ff7d90cd616c0fa49357682e252f925d55d1659c0b66c0a357bd4842e9db3212a952fb6a8fe25307993241ed5116aa447047d57e22651 27
private def n663 : Nat := nextQ n662 249 0xa07d603933f95e6b3ad3a22f2e811bec4eef260d124578a2c1f1405650f091ecce7d5ff1f502707a53fb89cabdf26e6959173a919221679d765a15e4d96f4fda3e7d82f43bbbd9b67b3e461fcf2fbed57c593ef3f305c9844c89b3610d3a5d3b4d7acecdecbf79760b52263f7d8912fda67d9af6b6
private def w662 : Triple := fromJ n662 249 1 0xe43baa9f47c34e1e0e36544c678d20582cdcef478a618fb5a1599f62f3fec43230fd9bbde2c66435613607839f75999abb77d3d2c6eb45db0e68f00d42e63c8dac7d1babe616165109b4e62d3d4e56237682cc653b5b6c11a15ebe351c1c9254c306964e352d606ac84c0498ece92491f284abf21901570aaadd9ae35795fec99dc2a848b9752c5a6fc90666d967b28adddd67dab0bd7e2244ff672e5ed960439dc26b3ac30be4e28090b931e6224092d6cd64f8780f8d8c4f7aa1f0ac7aab6f8748f1181b5f92fc947e7cf234b1d6cc5e60e5d6cc7ab592d510730090bfd47fee48213816cc287a00ed1f87 7
private def n664 : Nat := nextQ n663 657142 0x43ede2a44a4a1818d435ad3bda036841fb34db4ffb8b8eb043248edb56089bd5c2bd962576484bb56f639439dd63bd18e01ea1f8e131fb8c1407d77229ae31e5a93b9eb0b6c13d171b4c5e1b5271ee77f0000ed8458cc929cfbf431073413ee8a2e8e40969e5202702df75010aa13baeee75eaa
private def w663 : Triple := fromJ n663 657142 2 0x6407026e86011bf26569d2c04962c27a1e4a5e7d3faae72a9bf8ac849a2a0374bb6776333e51c05a8e552a4d0e64d66aa8ee568f7a6117b6a833602c3c1d16b91de2ada91db215286f56171398f462523ef1083b66060601af5d3fc142db4904acff519a496b61a466ef0d41a1d4130e42fed20553e5431546265a45716c032357402d38d48f1d54b6844451a11f9b29bd0f78c78f338f70e6bd97523df232996a2d16e2229cc03dc37e48724712673c57296f7556ac91bdd1ed6108d130986663fdfc69572e03f3821cf3599c7d744ac5b25ef78040644d39c3866934ab789a6cca482cd45e07d946a814 19
private def n665 : Nat := nextQ n664 295078414 0xe5d5b3ce5ff47c27612651219dd0037ae6bcc60c5e234469bbeef5bc43aea1d108fb5024a3796164f91b2573f433eecfccb07e799e2f4bc87b62899037d9caffc01abe41222739a6717858c9804a71b05e228cba22430947a8d20868139aebf7d6c7c9db3e5bc052ab59e8cc2c977f662b
private def w664 : Triple := fromJ n664 295078414 1 0xa218e75fafcd1da2e8dd6a3b80d85fb970eeedf3f5631374238f6cc4f682a3e858096cf3fe19a838bec568512cad8cdb6462848d5902433bf2c8d7bc31fa22c9119575388bf77e76e4f068e5845afcc28731f6825171cc1ce6f509d6b0d45057898da53e11b9aff4ddd58c5776355670008c0f8d92bf4a5bd54e3649a6459e98430c599346dafc9cec8c5fbe48b0a51cbc15340a608f43e41fce32585907bd1bd90ce79bc646c20c700a2145e413646f9fd300ce5e4c7e71671b3f4a3181c8685aafd2baf1e7a28c9b2ceac03657af4bf69c19a772814c0638867f19a82402350f5b40905f73714ff 28
private def n666 : Nat := nextQ n665 8054 0x569dc7400429c8171a64773dbaba834a556a2650d2096c5efc4b7fbed5fce735631ae30444998d1a994b575e44ec60745e36b0e89f35fb53342fee1f40630be318f98ca0dee4b73a223361024d6832b097afb04f0c74afca5083f8f577c58cfd3ccfa0861567a578687dbe4b0405f1abdd
private def w665 : Triple := fromJ n665 8054 1 0x2707c1b7ea81093efded457c9052466177d2e337571f6c81190eef2e2d4028576aa3994636288fd77b8ce1f0de5cc573e86628424fd174c95c2ad2b7620a08c649e40fb6c595bdf5cc2cf5002b4658d614f1090cdfb69b1a8e05ac4aac8850d7f661c82474d0102623797053be780de0cb8bc4c274b2fc56eb46b36ff86e38b22e04ee1a4202702bb54f57857a757c0c82535f5e6d309b6b3d017a6ef20e6f1a9b73f9284db1ea5fbdc8c47f9a3487c91b8a1e76685587d882dbb6b7cfc80a8e16e14c1aa8d01d55ab4ddf6ec9eefe27102a41885267f35e7171729eb15f4cb2a2cfc55456 12
private def n667 : Nat := nextQ n666 50552859 0x2d768570956d619121f26482fc8a595a1e68cd663f372c10b29806694d1952af666953d9e4b4ec2ad8526692871d9f6f8262db1358e6fd228ad02da81775c23a25e58e3911150c8796f216ce0c4ae5e0479ebb5803de9f73cbe2ef0920e071d2fa08e2e100fbdc8fca4e9b0073dc6b
private def w666 : Triple := fromAB n666 50552859 1 0 43 25
private def n668 : Nat := nextQ n667 32 0x14af3de1327b93da782bd6b3e25489b06802feb869ccac0388f624de315160b176b408e967640f00f681c79fd5c07a46d5108ba2ebd16295fa6481564ad06ad4a1a31239afe5454e5bf87fdafd3d30fa5753c08b3b8005ec4f81fe3717dfe26773b1bfcf04c091d5c2e3c4d439607225
private def w667 : Triple := fromJ n667 32 0 0x33c7ed5b7e91531d8e3ac873fc2f6b3a57aa26cec29ae09e1b0ef45b73c496d324d128076986acce19cda20d6375da78ce78dd2055a4b0e4b1c01ae4f702ea84716df71925a3595da5783e3f9146515638a4cdcb9cc21ba0b2b2181b1017e1c2d4acbb92ff11326ddf075369253129ab8f36394d280b2656af74e37ccc98cef225036b5d05816f96c47125054a73d680d935c6da7f079c69d1838d70d7bc50866bb80878e7a420036e1d587701b319cc057959dfc6d28befd9c93a1e53355eecc1ccf0026d5088a67709a122046dc5dc313aefa296df541869c8f679ef3c25db0 5
private def n669 : Nat := nextQ n668 1229878 0xe2fc59760c2b4bc1a2927fd01be53394e1444911f6bc0a67889813d25b259c1264461290791066feec919cd013cc8c279aab1c25d7fa73ad71f241bd4104a8d2a10de02da1d27599b42306151d68fe6226c8e48fa8ad559d6f6fefd37edcd51e519a087759f49fd38bb0b9115b1
private def w668 : Triple := fromJ n668 1229878 2 0x1ef3c8c04f393d55527c7d2ac523fdb3ab6b2e825784e0fffcd521dd7542a0b5afa8290baea3c27c85c3a9dca0a3758420c8106fd3313bfef813be9344a53e94865bebc8b211e6817b74d647a2b052841293e3ad66072b995865d6b69ebc453cd04c506c8a2958ad45fa72be412946e8e4615831d45792d2e03a1a2728cc7ba09cf49cfad8a750e6d775311dcf5a80b5e65e9543c0e600178018fa0252ac8e7bb28291b42434789a50dd88183510830ab2d12a83101086ce621808a559a2e54cbb88a6c1ab600ff4152ffb6f125108800c6682e5cc65ec477b004a8d24525546 20
private def n670 : Nat := nextQ n669 37132555213464 0x1948a05409509e85c43817f00cfed9b2d6d3e770cd2794e96ce294d22f2e2284095690c39a2a995ea05c4529bb3df3ef0819e5b49bd42157182c0a125fe4290f1199f2e8196e5b6e9f7ff7b5f93bfbd8ed3700669e224d5d2d794a64ceb5602937ae855a44c24bbf7ad
private def w669 : Triple := fromJ n669 37132555213464 0 0x1a2f02daab0326b4aebac388363e27904d47d4891eca135b10a31fe1c38718d65df600bc6958faff0c6660bfb98893153d1650f69ff9e69e715ab33e52156de8236a6d05b973cd92d09284d73a2058caa0513600766512f7e35cfe899962c93086ddc77a2568beae5ef5368deb783b95394570d11ee278025b73160ea93eb00bac58bbb613a581f4c2b564ece07869db22ab4c4d9437e44c6a2d3fa6258eadbef75b60cc5da74cdba7667ea8b5fc413444f6e82448d219c90a75b84c04ced51566780cdf67c346284aaa1ba67190df1f3024c4753751fd34a1fe0115d0d 45
private def n671 : Nat := nextQ n670 37712007 0x6546f84371738e9d9c060afd6302908d9ea0901f5a3925c42885c47a75e70e7b60a1602e9cbff5d05d6ec9bccdc0f1e89506336db4d13dc1452af55d1a8249c404058d53c26cf1c8a7a772e680bac5a02f6d301ce09c4896341e8b2fe3af401a0b1e9a5bb2f9fe39be
private def w670 : Triple := fromJ n670 37712007 1 0x712389397f149f4767d1f2b0622b9f55f8b142f79522284bdb6294deea8d48ba690d50ef5309b4d10910dffd812a3bea355da64242358fca7517e35bbb320e54e4c4c281a4da044a389d6dcb4de383f344a3efbe8a783bec492a14f6dbe9fa85246259408385ff6199b315d99cec92ab77b4e4bfe4943b698490f8a4330f214d58954c8dfc28512ff60947d0bc59dc37563395f1b2165c56f0c4c6e91ce321b8346b54450fceae046d43f7ed397f5f52839d1ad9746f5094cc64d47fb2caf16cdeaeedbda4fa1fa2ec5f63922ac29c607416dc82a576b35 25
private def n672 : Nat := nextQ n671 2302283275446 0x436ce059e21083d87d637cd46d1bded3cf3ecad0cff31f985c35bf3fbbe6368ae27b616d61f36297d0fc2171139d6a648d5d1346e86b19f28ac7735eb36352ec5cb63e89f1809a9211d41b54ee14d347f76bc9ea00588d5540f6c73a63a46f9b49c04425e2f
private def w671 : Triple := fromJ n671 2302283275446 5 0x2ff5dc558f48a3e5b78ed5eb1a376e796ff7a08fb6df8b4c43a9a6517e47e13ba4eb463a4859520da82c766cadf3d11da266fac9eb69e98c20238ad978bda3c956a9ad4652830b8bcd142e984bf1c951b7eebe5a56a9368cc24c3fca769e744673b684c47957ddfa439b98b1c6f7e9d920d4fc977a6caf5ad28f0d9b98e74ca49f0a6119b356915390b18a279fb71e4d6614bf5f2b499592822471ef11bc0c82c2ad0727465d14240f519375c590c67d25240bfae99243c8fd6e8d2e7faee087840794f5288f68f5129b7b8c8d7139ec62f60f47a 41
private def n673 : Nat := nextQ n672 88 0x4098c2c49524f49624006990bbeddc12fbacb4a08b5e7ff36df8b9c27958c6b846ec694dc738b45c5f61fe3dbc8ec6bc5ec265b63469090262ca54dc559b14573cec496ebc782e1a5c13f3d5263beb2c8677bba35ba73dd1c0647e6b0becea99be82b0d8252cc4
private def w672 : Triple := fromJ n672 88 0 (n672 - 3375) 6
private def n674 : Nat := nextQ n673 8748568 0x1497675e596665cee62513e6189e28384a90755146493b85295e80584c3ca40803467f4da67c79b04443968aa84d92bd645285797ce49f07f62f0bc5702acdd08a2028d2d926bcb7edcc6f4c79093cfb4b56a9e7a54e947a2f8a9e37dbf826fb64c00b4b44
private def w673 : Triple := fromJ n673 8748568 0 0xd9c0d60e2a94dfc2764685d2f44cbb76160dcdcfffcc4a3579d195dfb884a5e0116f512c45d7140cdd2c7317562c1833cb8d1712e042bc641e7e2ae2fcc6d404fe48b580beedb79a16b53b4b068c99f92e7f17d2641f65719c9914d731fd3a21f3e49eddc969102e7830405cf4b7d414e7c0a5995b4cc31b5c1b0d7f5fe897f02cdf600af972da4f0913461d08c1eaaff47a255fd9b4698397cd1585882e21d9d96af6b8bfd5ccc8073897d88eb9194c607edf1a3cd60945b3d926a59d3fa256c1526a54b086d8dc2513087fc848 23
private def n675 : Nat := nextQ n674 16 0x5020c2b537470b5f249f1155dc0ff4d32bb37388ffa5a9670852eda68a9711c0f3b4692fba2fe648662c674e6f8bf67d8b886140c4af1b46b4cdde11fc29ae72f82fddf319d4c7e22050c08b8833ab0610ac798e6e8255151aa9851a661cae0695d3e649b39
private def w674 : Triple := fromJ n674 16 0 0x19a8e72cfcbea1d7e1722a910e30cd41b11f758e50c688922430431d3b7d0be274078634f1c54f8b9c9bee8aacf32cdc1f6ef770608b2873c1d53b0978920e233e3143170d80702e634682a9ed4a8c27216266ec456dbc2fb2e8f7706b242c5717c0a35acc32bb4fed6d92fd107cd9b99f33dda53a20be53edf57bcdd13e5910791ed9ec9f556046f5e6e8ac8b50557642cd85bc47ba7422f32b6ca2d141d5cd0c57a63919980b961889714bca423cd6c4d9fbf2de0de7b368e3108d12e408a214b539a5ef19cca9d2a0c1e 4
private def n676 : Nat := nextQ n675 2893548 0x37880be0a42868c25e7ba1bc43ec9b86c233e2838a1480b00db1cb52f19fb0d2475f2a2d12b6c97913a49d7ade35357088ad6e42e076eee0cfb176ccb91c453c049c0550412a695e9b2c408e787ed104602d2543a047d3d225b12a561d7d163c0a6c42
private def w675 : Triple := fromAB n675 2893548 5 0 1 21
private def n677 : Nat := nextQ n676 14720332468 0x28659b2d23cc51c66e0321724505521bdf96d509c5a4a9c3446ca6dd37f9b28897f8c33c9f9919db176053de99f33f6d2ee0cbba1a6ea6d73cc058a405eef137e4b69c9f3959a4c72cf0643ed6b0df50e3115e4cb7672fae3059d5c2696cded0f
private def w676 : Triple := fromJ n676 14720332468 0 (n676 - 0x3a4b862c4b40000) 33
private def n678 : Nat := nextQ n677 7920726053738807020 0x3ae1c79ac86e9868ef4552887c3232b30d5de7e726dba49923bc3ff3a9f75c075c090dda147e40554ee28507d7dc878f5e908cf8fe7e5544d556e4f56375a79327a5d796b51e508ae68e7aaeb9b1abe04e1274e8310729072684f
private def w677 : Triple := fromJ n677 7920726053738807020 3 0x3fddaad804867070558b6ef7ec2bc121af72440a388ab16684acf8ead37b0afbd57d19b7844a4a8ce6b6a5f187f81c2071ecb81d393abd89fe65d332865a1561cac0d111acfed04b36ec6ed1b0286de3f597f1557bf811fc0f9bc575cd4d7b166c9079ba70b49624378d92b12040428dd9ad0ba62434f5d18e13f0105db4f7bb4fe51b1e92d3f604d7feecadd7af362a87be7eb70a0b5ee3308809903af12c1f9d2f28f1cb430981127e14fddcb6545ae2b2a1e3823537e1f5353268196a338d898173d3 62
private def n679 : Nat := nextQ n678 843700890 0x1be1962de32beb86d834315e993d67991766c5f21ffdab8ce2eaf1218881af949441cdea356bd445be92683763cde71defd4d3a6e9a92a3eef2c2c7b8781b73dbb564356c6d62f4d7a05c5295988d2c569c3378e528b5eb56d5c86
private def w678 : Triple := fromJ n678 843700890 0 0x1b3d68f4fb1c75c91285b59a3313e471daeadb021649e49d43bfdd69a9c3cb62f497d054773f6707879b542fcced0a41362b7d970d0ecb218de459d0cd60bd25be8750022419aa4096af4772a97d194a8dfd24534872f40a473b461277db60f5963c44f97b8709849abcef7420cd962df36298a239eb491597e0f6be098b11334c9b1ba50e6f7bf7955622754aa126b30322d20fa97409ac8072f75d3aafa592cf3a3b0f05f3780ce7171a14bb966962884e804574eaf82d22099f4a9 29
private def n680 : Nat := nextQ n679 2891 0x6a4fe74b693183647af237383b0853ed333b9a089be5a5549f65d97fce0ee4e95f175c9da5b8a62d99132c33c872fd219aa990946a88668f78673c6701cb33ecb9f1a684616225fcc07dd3829f06c4485ff0297e859b2de6b9f555
private def w679 : Triple := fromJ n679 2891 1 0x1dee4abaa6011c6332f510342744945a38d500276edf44322b7ba373e77a2e248347f2dfdc5173f94a409071ae1f3bdcc3988aece73b53b22d9d91b227a6cfc35d08b337e84d74ab014e9c60b935b6821b660ed77c461ac83d4377a29260dfdcf3cfda8c9e08fb9cf8137d31cf2a0fd711da0dc8d2e1c9da3620d3084f3374f276195889a7e7c39b6ea21691a2db2b0ce59e8c3bccbf695ef74086738b175053e31943c01dc6c2b45063cf9826553b611bd20e57d65b75f03 11
private def n681 : Nat := nextQ n680 31877747172 0x23c08977b075224394406640f22867187c1992785b7f48989a5efdff1cf9ddf3933937f4dd03cc695fb49fb25c66ec05370d26da976cdc58cfa5ed64fa53ebe48a79ed10b334a42c55d95e8865fe6c8597a0ce41d650ba7
private def w680 : Triple := fromJ n680 31877747172 0 0x594e95a2bd695ab1eec1df95307d13f0a818895bf07c500f2a9d6bc07dd8c605481d9012daf3ea8e26c1ee81bf27439dbfeb6a9e3618a1985ca210f610099c42b1766f31ccc1c4a68ffd9ab53a34d5eb176716e284e772ef94f1f0b7e3535a7c026d6f97c54ff13a4441bb8c25b8c64ddda7760a8c47ca36807030a26753e77560f9fb63630d06a3c67c78907a55d2198476a824b5771c7c0a4fa409b43c08fe151a598fb4d53c8ed2c8a0cafe839d7b6e4b3a1bc7b82d 34
private def n682 : Nat := nextQ n681 947914476023 0x1e48990c81300c60515b482e663243039ee314af90abe9f6448025adbdd1853f06181438890f86ccf247ee7790cefcd9a45aeedb8612c1e0c8090456010f15b762a34b11f46fef3a97be7f88fa598ba3bb27b528ff
private def w681 : Triple := fromJ n681 947914476023 1 0x1074e94cb808d5eac00bb2a685850faef71aeb16aa4be8752a0df512854dad91b8edad918e3b6f9782cddf69ff4df90a15a76612d688e0691eadcef5d289f3071c52c20de9d5efec6bed5b93950185973f1d64faa9b923ad6939448203d69eda68fb3d59810fd470f63c3e970edd7594634b9d8f916dc43e57a5924c89eeb00867a7f7d856c866c085238f8a3486af41d22b8442738373f00a98055de10850cd244bf9b3ea5c9a0c6fedfdc2186fcc46ec948b 39
private def n683 : Nat := nextQ n682 347738791885 0x30352c551bff812a72daa0d984f496fa647e5b6b13f898086965618bfdfac3df6dacb410f4c4a56e0f4edbef469e49f8036b8ef571f3ff8014e2e903bc5710a29a125dedd6ca702db90725d204e93c9f71efc
private def w682 : Triple := fromJ n682 347738791885 1 0x40c1173d5302b212d1b4cf7fe90b9280b92424702edf07038ee110c95d7a5b74fe3f1b6a1f68ccb6e2c2c55551d7e5843a31f30988cc825354a366f3ac04d24c859fa354c40d290fa1439721d308b8523628490cbfd409aee9e78c0d80d6abd278211635a98a661e0152859505f7ff3d304f6fd563d2e919ae58c8829d78b65de69e3c396023dce49891dabfe88e02bacecbb0708767fa3c6f4dc9759ce2e210b142c27f36ddc1ca2f641c7b7a9d 38
private def n684 : Nat := nextQ n683 122514688 0x6c200e9b1b216571134706da2078f8fcc4e8388156595fb0ce17727842876df0a21c433cf9878a4a08f3938de7053b7e79831ed629377e35add35130219ddecb7caca0a00c89a8fbd4b87b47bc2e8abc937
private def w683 : Triple := fromJ n683 122514688 1 (n683 - 0x2245ae8000) 26
private def n685 : Nat := nextQ n684 253 0x12db876af67f54db0c17b4ff881174459b2884d50411c970f925598a2822c2c01a8103ccc4ec1c540ce30b682391df9e7339ea290cf4fe0a4e687aae7d8a7fc19c46379f280e352e031cdf8226ea024ed48c7
private def w684 : Triple := fromJ n684 253 0 (n684 - 884736) 7
private def n686 : Nat := nextQ n685 1559635788735896 0x1a1578ccc88314bd4ec42930ac75c0faa78ce2c627eb9037146dd5f353e0f7b54d02a7eab642760076d5471a025f3dd0f326c4f56175d530bb1668723aa62dd391d0eb1ae924bf5bfd5eebd9f
private def w685 : Triple := fromJ n685 1559635788735896 0 0x150e698d890338279067a1ff8a7edbe3a01677592ea4da1c235830f7b1d4332aba7786fe593fafb7878d22f5fe1efdea412b95a981b1d578289a542f8f1c7d879db8e5932405b4016225106aba88aba0fa76988b270843dae995d6c8c70d3144d26dccc5b44a374d861d214b2878ac3e81a2614c6cef3a736ccda5505a24102bf50800a38d8bd8d37bed65bce25e0323b0df300b5fb216edc619397ed7ecdb2fef632bc0ed 50
private def n687 : Nat := nextQ n686 362 0x3a4a44cef067fa77ed93708793c57ee1b1d4719d8090f95832e2a94c86ac90e817895ee42fff292dfa205a5cca59c378fc8e0c6e5f8599c1b528c80846efa95f68d3d4d07fe195b7be3839185a18d
private def w686 : Triple := fromJ n686 362 1 0x4010c52da9bcbb6f2ab447143bcbdf244d2dacddd2c294c132e16a7e8bc05ad8239a11d85f07674c3a8b59505fd48beabf5731dd05b7fbe407a3920a4154b7cc6c0b2e6df8e6a3bbba07bae023ee1587a250770e3d58a83680b2203e639a820dec3aec69f4f1ee2618fa0d10098d60bca358bed81e31a0956369b5235913137dd1604594b691b6f8cec109a86f40a88b474ffbbbefa11d7b9cd6869ffdf57 8
private def n688 : Nat := nextQ n687 394333 0x6d6350a9ea1e67a7dbfdd2336202eaab5a6b131d9f6ecf849d99a06b8147b5a5e74d093a3bdfaf1e45d0f8da010b891b4e9c38c3858e4a8355b79573b093f735698bf1fb56cb5ffc1e6949de6
private def w687 : Triple := fromJ n687 394333 0 (n687 - 884736) 18
private def n689 : Nat := nextQ n688 112 0xdd096be8ca185adb6a44f4fa78698ca9087aeb0a7f6cc392cf2e4fdf3f2d576c64701c7f5fbcd02b87156c352da4a365fd7c31189084b04bc7b5b4e8b3d280d2963e86224fa5eae7098544259
private def w688 : Triple := fromAB n688 112 1 0 13 6
private def n690 : Nat := nextQ n689 13 0x5e084cf0d80ff3982d4add8f850f54bd1e157a8255edcad28a8428b87fe105586e4a1e3870cc3b876388a2b503bbfa3637d3ce9fa410fe650aa38caf5c608f86a4242dbcad0a9cdadb7f0fd68e
private def w689 : Triple := fromJ n689 13 0 0x1c57639232786b756f658e12bf327c5cba20baf5190625d4161ff4688d0c442b02a1461d39c3829d32ed093256eb268962c5dedce39c6211dd5c28c7fd37ca7e36fb1510415fc7c15e9e189e78c25d9333c01a61edc873fb0bbb46f25d2cd353b8980ec884fa6e0bb1ee80f55dbdcd1d50fe0e36c8ad704ef054ee5544f85ab27b77b1d2bab55414e6219dd070441cc4a21ecc965db2210d77d 3
private def n691 : Nat := nextQ n690 1164 0x41786a744c91a35bd13a96dc555ab9504624721f37fd509e8b44f5c6c0559fc690da25b4539bd7bc966b3df8cc98774b6a675d00b00afaf317323c70f2a14e29c2c5b3afb3945333383e7901
private def w690 : Triple := fromJ n690 1164 1 0x17155e55db3ed99f83feac15f94452eaaa725fc9f28e5374476300405a96a17e7336d98eb4cdd3637122a6cac207e7bc62b7c10b68a055f6ee9132544a87cba8f3e4cd8d07a96605145dd4bf92943062734eaadfe9318c2bcc255f663f7ffc7954018b72d9b06118d047bf70cc8dc7689f5a858534639b8ec63aa38649ee86a46052dee3386ee52912c3746be57a9da6fac0966033c72980d2c 10
private def n692 : Nat := nextQ n691 28910 0x12fa8e43e364e95a00fdbac845843889256ce7458aa2c4c6e72bb8ad098be24b0542344749e60077456bdf4a6dfc114561caf034d51ff346decb7d37cb3e6877897c1d5e995e587a0648d9
private def w691 : Triple := fromJ n691 28910 0 0x4ae840da05f0d3540028217e29125d04dab081f68c5d25c166b618bee875ea598ebe2d0f56813823682a51111bdeef8cd1470ef78554125c557a5ecb4eff5a202ef9b7199eb3ad62412ad40b114f5d1bd58a2166ad3c07137d5ad2e52a138a9a1c3dd160a8324e6935145a1841601ce295a5c43cae6324df76f5b09e9c9bccee253d1734f6f576e1620ff9618468390bc5cd7828fcbd88158 14
private def n693 : Nat := nextQ n692 125340801 0x14d4812e5162215319526d970c6886c070d91cb4039d3babdeb515dabbe622c4989064ac5bf669f5741838ac29b146ab3118ed2cbaf28fad8d6af22a0ffdb87fd0676e0565425348
private def w692 : Triple := fromJ n692 125340801 0 0x94a7756524c6b0366fd6fb1ac874648b35db6dd4fc9d5810270852fc0106f0a40714167ca165de7427573af026fcf4c9e99068ec78e4ae8f7eca59bc3de871c8b24c018682cac4f6fcb65a57b08f06ccf8df642081b673b40f4d2ae8f5faf081abf9bf3bccedc990b9e2cad1038c9a332c6eaa11967243f175b271f53659f6c50a40b57979c7b5b3a86ea45b208f1f342c013092ea6f9 26
private def n694 : Nat := nextQ n693 6733 0x25cafbe58b079dcb235bf3d82c8069950b468086bf41f0eaddd73a9aa7d73f7bc0151879fb3e6f703a3836f12bacb97cc9fda3c6f2466bb507f5224d15e019136e16c3f38430b8500
private def w693 : Triple := fromJ n693 6733 0 (n693 - 0x2245ae8000) 12
private def n695 : Nat := nextQ n694 2 0x4ad1787d022f70d5f7c1999682760152e6319ca1e4311de6be63970e7da6311cb6643ac0d8f9109d0e1da0c03e9eec6c39d9542a4dafeb79c8bf506bd0f68850dc9d52699bbf847516
private def w694 : Triple := fromJ n694 2 0 0xb67bf27c99b57fe071493fd73cd09504c19c93f87eb871460ad94d317fd7001385af16613d0ae7b4496b206695e6ce9f650098d3d6bac570ee3867f32d5ee5e108fefd6e40c3804b9aa5d9111ba38541ce790b0569316dfe1d48c213f1e0b91a01648c9adc58f00c9a1ca1d6c51957ae8082bec46cfeadd8d20f30b102a6b2f14176c4261e5ae00c569fd8f6998eee49d67 1
private def n696 : Nat := nextQ n695 53023733 0x344d420b686986057641aecabba25c2cd06176662996cdf384d308ea5dcefc7594285550a9c87df48294e010080b2ddcc0027308613da6678d9f6282e8c4ea2a98919e429ceb
private def w695 : Triple := fromJ n695 53023733 2 0x9954b08c730e4c71d07d56510d6d19eaf3b92b95a7485e362cfee67b493a308a9fa4bb75df5b9d249ec91894a65073144f8e2de85cc29ffa7cdb02ac9f7d59429c485bea06c745781ac6ce8b6469e13edf0cf14eb751ecf2114dab20a876be82432123df9cffa95f7cd03a8ed1ae23d698bdee5370528d01892920679c0488764219b33df5c70d993d410ee88a738ac5ec 25
private def n697 : Nat := nextQ n696 775091054589857598100 0x2229285dfc4108af992799851c94b300efaa662899a9a96bd6876547f5bdd048eb4260526c5b1969504abed85e4198811ac29b3c0d782dc2d5a5633b4717ec
private def w696 : Triple := fromJ n696 775091054589857598100 0 0x64389b84ad274179b4ebf2acacfdc21401a0e4e646642b94bee1880c150c9c596d0ae1522d9f9fffbac6378945331e427d5e5816a4d7d51881e60245d632b073c45859eb4ca41b10e5aedaa671a6c9858c4f4765296b47087e57eb67134b575bf71de1122320b1bc889742234846f106d1227ba0ffeb468ee5cec850cf3e4b86a632b415d4038fea9b8c8eff830b 69
private def n698 : Nat := nextQ n697 8556 0x530e5891ec46fb0f94d6c51326ad07c299dd2bfe31b70a9723b8e2267d4aa6807f705c4e7ad7dfecfc1aa69d08542b39ea834234c5871216180569e3716383813cd
private def w697 : Triple := fromJ n697 8556 0 0xaf169ea8c1d055508b40ce0a10f7a659c95456072147da1f96c69a40c56ccd4bb89cdef68bbf2b45812d95ac77379fb077c6322292a04d0e7c17debb362579d1354e7eabbfbdaa52f1ca60d4c21e392d32b2737a56a992dcea46647d81190ef728d84e6ec96283440aea2c8152426fa372f9b2d032ba5b2f73adc9fc2868307db7678079b7b 13
private def n699 : Nat := nextQ n698 76417742 0x74969aa0be0edd90b64bbb947076380ebe3f8d4975f2e68415e81946c67eca1b8c94b9ff38b9f3e5a7afb0824e5d9eb4b585dbe33bea80bb3541ac45e952d4
private def w698 : Triple := fromJ n698 76417742 0 0x48621cac57e4dbf7cbc15081e994c2aa435f4b6fbcf0e74001bbcc2ed28b9766372664023cd024d9ae2f5da02f39f2af9909e8675b12df2792c220c986a48e093c1373411a9dacd7c2f35c26d4b2a400018088d193e3b63143bfd221aba68cc656fee4ff76a9aa54efbb531199edd557470206700254f8a8ed10da8606043a259e17d7e5 26
private def n700 : Nat := nextQ n699 896784375596889 0xca9433955d54ac1710f9e7fdfc8f52b938b0b1545179d496934e93d7c85e25d0b2e46386ebe0868317bc9e29e1b0bad592639ea424975d2d444d
private def w699 : Triple := fromAB n699 896784375596889 2 0 4 49
private def n701 : Nat := nextQ n700 16463864 0x8fed4acd8c3d1224f0d7665840553509843182805c683e0c8704fcb89b63b37ebe024b9e847f35fb5d20094ab650097dab3dcd7c53631177267c1
private def w700 : Triple := fromJ n700 16463864 0 (n700 - 3375) 23
private def n702 : Nat := nextQ n701 147111412 0x7ca342fd09f7b16d161b54aba356c594ec413d81687a4d89e524a8d70ccc75717736166e9f244c7808c771c36828d10560b95fd16181eb123
private def w701 : Triple := fromAB n701 147111412 1 0 3 27
private def n703 : Nat := nextQ n702 27808497 0x274a4ca80c5edc710a3588ca521706b07120f78fbc0e6f6bd9b8a527c4ef1de9676faf0acaa3bbf5c27bbb60976f0bfd9b05d0db2e33d86
private def w702 : Triple := fromJ n702 27808497 1 0xc0ad01154179c93ca2c5d826d1f3bf0d122d39abd15502bf1178225f1f1218564ba65a633b4387f787d3da98cce56a35283e82db1b9fc01a672c079e3be6f4e155d793fa3fb769bf8242de67188a60912fa120527b116cccc6c8ccbbb99732e560f887502a5f08708b0375928dd1d1e371d573fb 24
private def n704 : Nat := nextQ n703 45587959 0xc8169d9fb378f19b0a9b72b49f434ea9f3ac17c066a4cd1f6c2466cd0d233743c3c77d9f97f9474a28be2872a82824451de869218ca
private def w703 : Triple := fromJ n703 45587959 0 0x6a66258cb5c2328cde5d2d042e4a78d11b38596db76aa241f971344052619f0ec1ecb264e2113c5d566099fb0e726f65382fbee0ab5e07ab9894efa9a0f6079817be16fa602528989d637f6458f692c42c0fd30bfc2d567d0a4b5fc67a62e5815f8f844b62a6b784bf147ff525ee9fc6d8 25
private def n705 : Nat := nextQ n704 6624 0x2217337942a4a67fcf692461a9e5bc7e3ab003c44c91138b409da30345cb837dfd891f2f670c098b672876c8b6590e9e4a6026e42a0
private def w704 : Triple := fromJ n704 6624 3 0x202193367369ed9e87dad2c098b2de7aa6861d87bcd1db405d8e340b27727a8c01db7b4a8cc6084d2be4df96daddd676a366f00cc6b264cb8a4207dca7bbb89de8a524fab1377851f532bbbcfbad5d952ae7ef23056518ffc9ef6a133a0c4e9c73f36740542584745dfaa1a93b19 12
private def n706 : Nat := nextQ n705 13132 0xae1238c8d28e9d82a1d1c50175b9bfab93230fc9b5f63d68a5438e627154ceb99a799e5c2b8d4fd4081e16a34229477bf28665558
private def w705 : Triple := fromJ n705 13132 7 (n705 - 3375) 13
private def n707 : Nat := nextQ n706 804825708 0x3afeab4b172268aa82ad2e1ac75722f493fbc2effe64687febbbe197b18dc54b924f7bfe97ea3389a9cdd78852ffffbad06f
private def w706 : Triple := fromJ n706 804825708 1 0x6a5602e7aea55651711674ac661242290f53fca1ad710e4da6f861b98312111499139da774133037cb94647747f4378fc2d85262bd437993fa2d7ef1dff47c3ed9b7baa6c8117871ef0ff8ae51226ab4e5447eed1153fe3be91e042e6d8e04c3c93c87398e638c2083630 29
private def n708 : Nat := nextQ n707 60156508904 0x2358875ae00aa1f2630d2e1e0ed6eec8ca1043aaff86b7e865c4087e47aca05ed1efeaa6e948d40391a414ea8e53260
private def w707 : Triple := fromJ n707 60156508904 1 (n707 - 3375) 35
private def n709 : Nat := nextQ n708 14425 0x1db51266ca5262b00821e75832d71439d2f10edbf31e91471cd74c57c586cb3886fa5170fdce21c0a6338a9a97ea868f
private def w708 : Triple := fromJ n708 14425 0 0x1026f7850588cfb3fb7fbe8476d06a432f97958868fc2737864882ec78353bdb28d20153de53c61f1ecd3953c15c75800f87504ed6f99c2e42653a4bc0315633e555098df3a1054a4a9e5a6a187a1ec1aad8a576bca9320e6129529f18943eecdd55a 13
private def n710 : Nat := nextQ n709 196 0x95cb4d53c5b84ccae7bb2c19d360cfbf90581279c28cadb260bc5242a28bf554a789b9cca7e273fbaf3a4cc4c77742c
private def w709 : Triple := fromJ n709 196 0 0x4de1892c3fd561ab2dfcdaeb1e4cd950748fcb5b31a7c2127d1d7420383405d7a899100191170bb865365f887c04a729d68bf0d93e3d96b47e5594168f6febc0d507afd2486e9b51ef764a8807b00ccaa71906e8df61dffbecb057fae228ef6c1 7
private def n711 : Nat := nextQ n710 160555332205079 0x1c22911febd5036c527151d22cae08dcd4d303d5dec2c9daa7b04a48664e439664f216cd7d5b8a76be7af
private def w710 : Triple := fromJ n710 160555332205079 0 0x17bfcb0979aef4e121a04df3655a4464cd65f3079c8c2d39801a43753f376ea38f0b95377a10a614488858a55e9f676708e99fda77b9e3e87456120ce7787b88d6ff678e8f144e4f65883178af4fd1774365f3daec0bbf3f1600f1df5be42beb 47
private def n712 : Nat := nextQ n711 1042 0x666d2a4a063957fb1a7a3d4772eb0703c702df5e6afe1e018ed19d73e9f1da2fc70059ea29db79fbd2d0b7f7
private def w711 : Triple := fromJ n711 1042 1 0x17ffb9098505f15d8c96a47e9745461b8b1ce03dd3f10279cd1dc49a49289621c7bee936209e050283572ef87b315f64d90d45afc28fb36d1a2bfa3756d42210cdbb033ee72f667138fa566fede9c4288aca208cd0bf4a002d42 10
private def n713 : Nat := nextQ n712 2332 0x21c1173b0684facef0aace99fd97fabb0ce429bd5b3999c40be689b02234ad7379f721f54f1c7d9b5ff37d
private def w712 : Triple := fromJ n712 2332 0 (n712 - 884736000) 11
private def n714 : Nat := nextQ n713 540 0x1a01f7690eca740f4143eaeb68e45c6e15657d6b7b6079df3c5970fd9c6ba9c342cd18317b2919b9fad6c3
private def w713 : Triple := fromJ n713 540 2 0xd8939d284df5e7c7346b6a84768bd48b5cee329e56d11a58cca26d1c738f7ef27668f49643c1f519a9746cd07f4e95ccb60961d1e727fd16b87565efd9303c59ae4acfffa75e59f73201ebf3dbc23314ac46fd6d7cf5bf 9
private def n715 : Nat := nextQ n714 4442 0x262432c663ac650094331b9eb2e3ae8620192c2f91b2697a9f5e12e1187f6a37430704bac9f116d404c7
private def w714 : Triple := fromAB n714 4442 1 23 0 12
private def n716 : Nat := nextQ n715 3330 0xcf6ea5a8ce7e15a591aad8ac6e0161ddfe987857e141044ab6cc65a9c7e8b6925a7128454d48ae4c28
private def w715 : Triple := fromAB n715 3330 1 5 0 11
private def n717 : Nat := nextQ n716 1483 0x7aff40dd6db78f44f691cb2489574864eecd65adb3637eea94e03e5d475b2309641f57e5c96d9e435
private def w716 : Triple := fromJ n716 1483 0 0x75517a55fb04cafb2403c4c3f16df9725d61bdbb2232764a0e7adcd5e47c64878ff107de882db2d0c30f7cf4cddc45fea8e0c6c7c6c73442f49a6d0bc585978a63467739bd3995b7a437b3f0efae8d95b52499 10
private def n718 : Nat := nextQ n717 863590729 0x31f2dacf06d98a477c0fc692625bae81d23edf84b03cb9581d8a553458353d304be8d909bb8
private def w717 : Triple := fromJ n717 863590729 0 (n717 - 884736000) 29
private def n719 : Nat := nextQ n718 2996881137 0x19ebea4cacd5eeb66033d58ad990044191f10bd14d013552c3eeb7f6e72d959b6a05546
private def w718 : Triple := fromJ n718 2996881137 0 0x6b6692d21039791cb7f32b236f785b1f94d677cbf187845c3f1f991d364b05db292650352d7ef5bbd03e31c56d277827b2d72e7325b6ec60286a0d377c280d1de844049b004c523142df54f06458 31
private def n720 : Nat := nextQ n719 63450164 0xe9e23eb6f5faecbd85dbeb65bd702afa291df918bc3cb52fdbc275c824b63efc7f69
private def w719 : Triple := fromJ n719 63450164 0 0xca2bf8394423dea7a18592456f04aa72278641cb4efcb8f040c02e6b89a89a800218077b9dc9edc25d844c9de4a91147ce992c9f7568f406d7c27d6cde5a6c9b43dca8729aa001ab734d 25
private def n721 : Nat := nextQ n720 373736192916676 0x16b0fba395e8aa3aaf81334e6871f454214e65e080054265402dc097f43b
private def w720 : Triple := fromAB n720 373736192916676 1 0 3 48
private def n722 : Nat := nextQ n721 3016431 0x3b65221de0d04a20561f5bd4c0ca9bda02d3aab6eae37e45c476240c39c1
private def w721 : Triple := fromJ n721 3016431 1 0xdce3b4d61ce9691151b9411a5c634d1e15415cda78990d576584eaee0e715b7b556addc36e19c3011d947c7871c138b3e5490dd16d36dbc52596101389434c0b8 21
private def n723 : Nat := nextQ n722 253309912 0x3b023503d6b68b247ed1dc289208cc998a4a7655c5a8382150b848
private def w722 : Triple := fromJ n722 253309912 0 (n722 - 3375) 27
private def n724 : Nat := nextQ n723 163072 0x2d6cb63b6797f286db734ba26e419392b08b02fd22963739bfdd3cd
private def w723 : Triple := fromJ n723 163072 0 0xe92575686642a6616640091a43659cfb02eec9cae214c6208d3a817eff683755d4f356c081a30a65cb76e762364e273059134a3e9a7d3a55a8313 17
private def n725 : Nat := nextQ n724 506614 0x10732bad95ca80ed77872b4e98f46d495a1e3c81be1d3f14eb499
private def w724 : Triple := fromJ n724 506614 0 0x4dcc1b88d27aa9518c2f3b54c187ab7290281a8d862e8f63ae5be3d4358dd24bf0ea8047bcd17da023d32571479ff5157cabae8b0a8cb45a0 18
private def n726 : Nat := nextQ n725 2 0x199720dde799f0820daae43a8adf05a50aae74de8a4c6c58ac2bc96
private def w725 : Triple := fromAB n725 2 2 7 0 1
private def n727 : Nat := nextQ n726 92 0x65658715215f1d7fe4544da2591061a406040628c0197dbe0675c
private def w726 : Triple := fromJ n726 92 0 (n726 - 884736) 6
private def n728 : Nat := nextQ n727 11373453 0x14e05b3e30b924729fc0e01dc434c1b74156af58e501376e
private def w727 : Triple := fromAB n727 11373453 4 0 16 23
private def n729 : Nat := nextQ n728 2145772 0x25218ea8cbc213a5e6af959c8b518c910e3260c34380fd
private def w728 : Triple := fromAB n728 2145772 2 0 5 21
private def n730 : Nat := nextQ n729 1562744546 0x26b487c6bc53da4d4395cca44e4e79eb6cb619a50
private def w729 : Triple := fromJ n729 1562744546 0 8000 30
private def n731 : Nat := nextQ n730 3421048 0x411271c793a1863eef481134b4589adc149176d
private def w730 : Triple := fromJ n730 3421048 0 (n730 - 3375) 21
private def n732 : Nat := nextQ n731 2511 0x46d602ddbadd449bba67120f05c7547234ccda1
private def w731 : Triple := fromJ n731 2511 3 0x3cfa20b736374894a1682bb21fbe336b5eb9cbba51052821bc06de6978e1b022817e596e0cd49534c 11
private def n733 : Nat := nextQ n732 25517177 0x301430f19e954f21077038b09ec4a690a2
private def w732 : Triple := fromJ n732 25517177 0 0x955ec852a786d2de85f8192dc9ebe1256c69e256053d1d335da196402edaa0c50c4e696446d525a 24
private def n734 : Nat := nextQ n733 93138 0x618d1557c70bb3d9fa78e6a3a57713324
private def w733 : Triple := fromJ n733 93138 1 8000 16
private def n735 : Nat := nextQ n734 5627543553226026 0x8681627f2d3287f1307b4
private def w734 : Triple := fromAB n734 5627543553226026 1 5 0 52
private def n736 : Nat := nextQ n735 11104 0xe542028670913ee955e18f5bf
private def w735 : Triple := fromJ n735 11104 1 (n735 - 3375) 13
private def n737 : Nat := nextQ n736 768681 0x29d1c30009313d5ee4c099
private def w736 : Triple := fromJ n736 768681 0 (n736 - 0x3a4b862c4b40000) 19
private def n738 : Nat := nextQ n737 722675 0x246f32ea671090062d63
private def w737 : Triple := fromJ n737 722675 3 0x147c405c6e970fa0defbb853128904ebdeb6354f5333ffe 19
private def n739 : Nat := nextQ n738 23793679 0x3e81bb549c614e4c
private def w738 : Triple := fromAB n738 23793679 2 0 2 24
private def n740 : Nat := nextQ n739 41354307 0x2717c0de42e5d
private def w739 : Triple := fromAB n739 41354307 3 0 2 25
private def n741 : Nat := nextQ n740 23130639 0x323d2003f6
private def w740 : Triple := fromAB n740 23130639 2 0 2 24
private def n742 : Nat := nextQ n741 3890787464703 0xb
private def w741 : Triple := fromAB n741 3890787464703 1 0 4 41
private def n743 : Nat := 0x45ab8215ea24d
private def w742 : Triple := ⟨0x1,0x1f6a4b3436ea49,0x23ef396a5cedd4⟩
private def n744 : Nat := 0x8b34376b3
private def w743 : Triple := ⟨0x2,0x1931480a5037b,0x393e0e9940f6f⟩
private def n745 : Nat := 0x287ee9d
private def w744 : Triple := ⟨0x1,0x433ec4c89,0x73fdfe085⟩
private def n746 : Nat := 0x68b49
private def w745 : Triple := ⟨0x2,0xc76bb9,0x1a3d6c7⟩

private theorem p746 : Nat.Prime n746 := by
  unfold n746
  norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p740 : Nat.Prime n740 := by
  have p745 := @prime_of_check n745 n746 w745.X w745.Y w745.Z 18 p746 (by decide +kernel)
  have p744 := @prime_of_check n744 n745 w744.X w744.Y w744.Z 25 p745 (by decide +kernel)
  have p743 := @prime_of_check n743 n744 w743.X w743.Y w743.Z 35 p744 (by decide +kernel)
  have p742 := @prime_of_check n742 n743 w742.X w742.Y w742.Z 50 p743 (by decide +kernel)
  have p741 := @prime_of_check n741 n742 w741.X w741.Y w741.Z 54 p742 (by decide +kernel)
  exact @prime_of_check n740 n741 w740.X w740.Y w740.Z 96 p741 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p734 : Nat.Prime n734 := by
  have p739 := @prime_of_check n739 n740 w739.X w739.Y w739.Z 120 p740 (by decide +kernel)
  have p738 := @prime_of_check n738 n739 w738.X w738.Y w738.Z 145 p739 (by decide +kernel)
  have p737 := @prime_of_check n737 n738 w737.X w737.Y w737.Z 170 p738 (by decide +kernel)
  have p736 := @prime_of_check n736 n737 w736.X w736.Y w736.Z 189 p737 (by decide +kernel)
  have p735 := @prime_of_check n735 n736 w735.X w735.Y w735.Z 209 p736 (by decide +kernel)
  exact @prime_of_check n734 n735 w734.X w734.Y w734.Z 222 p735 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p728 : Nat.Prime n728 := by
  have p733 := @prime_of_check n733 n734 w733.X w733.Y w733.Z 275 p734 (by decide +kernel)
  have p732 := @prime_of_check n732 n733 w732.X w732.Y w732.Z 291 p733 (by decide +kernel)
  have p731 := @prime_of_check n731 n732 w731.X w731.Y w731.Z 316 p732 (by decide +kernel)
  have p730 := @prime_of_check n730 n731 w730.X w730.Y w730.Z 327 p731 (by decide +kernel)
  have p729 := @prime_of_check n729 n730 w729.X w729.Y w729.Z 349 p730 (by decide +kernel)
  exact @prime_of_check n728 n729 w728.X w728.Y w728.Z 379 p729 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p722 : Nat.Prime n722 := by
  have p727 := @prime_of_check n727 n728 w727.X w727.Y w727.Z 400 p728 (by decide +kernel)
  have p726 := @prime_of_check n726 n727 w726.X w726.Y w726.Z 424 p727 (by decide +kernel)
  have p725 := @prime_of_check n725 n726 w725.X w725.Y w725.Z 430 p726 (by decide +kernel)
  have p724 := @prime_of_check n724 n725 w724.X w724.Y w724.Z 431 p725 (by decide +kernel)
  have p723 := @prime_of_check n723 n724 w723.X w723.Y w723.Z 450 p724 (by decide +kernel)
  exact @prime_of_check n722 n723 w722.X w722.Y w722.Z 467 p723 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p716 : Nat.Prime n716 := by
  have p721 := @prime_of_check n721 n722 w721.X w721.Y w721.Z 495 p722 (by decide +kernel)
  have p720 := @prime_of_check n720 n721 w720.X w720.Y w720.Z 517 p721 (by decide +kernel)
  have p719 := @prime_of_check n719 n720 w719.X w719.Y w719.Z 565 p720 (by decide +kernel)
  have p718 := @prime_of_check n718 n719 w718.X w718.Y w718.Z 591 p719 (by decide +kernel)
  have p717 := @prime_of_check n717 n718 w717.X w717.Y w717.Z 623 p718 (by decide +kernel)
  exact @prime_of_check n716 n717 w716.X w716.Y w716.Z 652 p717 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p710 : Nat.Prime n710 := by
  have p715 := @prime_of_check n715 n716 w715.X w715.Y w715.Z 663 p716 (by decide +kernel)
  have p714 := @prime_of_check n714 n715 w714.X w714.Y w714.Z 675 p715 (by decide +kernel)
  have p713 := @prime_of_check n713 n714 w713.X w713.Y w713.Z 687 p714 (by decide +kernel)
  have p712 := @prime_of_check n712 n713 w712.X w712.Y w712.Z 696 p713 (by decide +kernel)
  have p711 := @prime_of_check n711 n712 w711.X w711.Y w711.Z 707 p712 (by decide +kernel)
  exact @prime_of_check n710 n711 w710.X w710.Y w710.Z 717 p711 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p704 : Nat.Prime n704 := by
  have p709 := @prime_of_check n709 n710 w709.X w709.Y w709.Z 764 p710 (by decide +kernel)
  have p708 := @prime_of_check n708 n709 w708.X w708.Y w708.Z 772 p709 (by decide +kernel)
  have p707 := @prime_of_check n707 n708 w707.X w707.Y w707.Z 786 p708 (by decide +kernel)
  have p706 := @prime_of_check n706 n707 w706.X w706.Y w706.Z 821 p707 (by decide +kernel)
  have p705 := @prime_of_check n705 n706 w705.X w705.Y w705.Z 851 p706 (by decide +kernel)
  exact @prime_of_check n704 n705 w704.X w704.Y w704.Z 865 p705 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p698 : Nat.Prime n698 := by
  have p703 := @prime_of_check n703 n704 w703.X w703.Y w703.Z 877 p704 (by decide +kernel)
  have p702 := @prime_of_check n702 n703 w702.X w702.Y w702.Z 903 p703 (by decide +kernel)
  have p701 := @prime_of_check n701 n702 w701.X w701.Y w701.Z 928 p702 (by decide +kernel)
  have p700 := @prime_of_check n700 n701 w700.X w700.Y w700.Z 955 p701 (by decide +kernel)
  have p699 := @prime_of_check n699 n700 w699.X w699.Y w699.Z 979 p700 (by decide +kernel)
  exact @prime_of_check n698 n699 w698.X w698.Y w698.Z 1028 p699 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p692 : Nat.Prime n692 := by
  have p697 := @prime_of_check n697 n698 w697.X w697.Y w697.Z 1055 p698 (by decide +kernel)
  have p696 := @prime_of_check n696 n697 w696.X w696.Y w696.Z 1068 p697 (by decide +kernel)
  have p695 := @prime_of_check n695 n696 w695.X w695.Y w695.Z 1137 p696 (by decide +kernel)
  have p694 := @prime_of_check n694 n695 w694.X w694.Y w694.Z 1163 p695 (by decide +kernel)
  have p693 := @prime_of_check n693 n694 w693.X w693.Y w693.Z 1164 p694 (by decide +kernel)
  exact @prime_of_check n692 n693 w692.X w692.Y w692.Z 1176 p693 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p686 : Nat.Prime n686 := by
  have p691 := @prime_of_check n691 n692 w691.X w691.Y w691.Z 1203 p692 (by decide +kernel)
  have p690 := @prime_of_check n690 n691 w690.X w690.Y w690.Z 1218 p691 (by decide +kernel)
  have p689 := @prime_of_check n689 n690 w689.X w689.Y w689.Z 1228 p690 (by decide +kernel)
  have p688 := @prime_of_check n688 n689 w688.X w688.Y w688.Z 1232 p689 (by decide +kernel)
  have p687 := @prime_of_check n687 n688 w687.X w687.Y w687.Z 1239 p688 (by decide +kernel)
  exact @prime_of_check n686 n687 w686.X w686.Y w686.Z 1257 p687 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p680 : Nat.Prime n680 := by
  have p685 := @prime_of_check n685 n686 w685.X w685.Y w685.Z 1266 p686 (by decide +kernel)
  have p684 := @prime_of_check n684 n685 w684.X w684.Y w684.Z 1316 p685 (by decide +kernel)
  have p683 := @prime_of_check n683 n684 w683.X w683.Y w683.Z 1324 p684 (by decide +kernel)
  have p682 := @prime_of_check n682 n683 w682.X w682.Y w682.Z 1351 p683 (by decide +kernel)
  have p681 := @prime_of_check n681 n682 w681.X w681.Y w681.Z 1390 p682 (by decide +kernel)
  exact @prime_of_check n680 n681 w680.X w680.Y w680.Z 1429 p681 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p674 : Nat.Prime n674 := by
  have p679 := @prime_of_check n679 n680 w679.X w679.Y w679.Z 1464 p680 (by decide +kernel)
  have p678 := @prime_of_check n678 n679 w678.X w678.Y w678.Z 1476 p679 (by decide +kernel)
  have p677 := @prime_of_check n677 n678 w677.X w677.Y w677.Z 1505 p678 (by decide +kernel)
  have p676 := @prime_of_check n676 n677 w676.X w676.Y w676.Z 1568 p677 (by decide +kernel)
  have p675 := @prime_of_check n675 n676 w675.X w675.Y w675.Z 1602 p676 (by decide +kernel)
  exact @prime_of_check n674 n675 w674.X w674.Y w674.Z 1623 p675 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p668 : Nat.Prime n668 := by
  have p673 := @prime_of_check n673 n674 w673.X w673.Y w673.Z 1627 p674 (by decide +kernel)
  have p672 := @prime_of_check n672 n673 w672.X w672.Y w672.Z 1650 p673 (by decide +kernel)
  have p671 := @prime_of_check n671 n672 w671.X w671.Y w671.Z 1657 p672 (by decide +kernel)
  have p670 := @prime_of_check n670 n671 w670.X w670.Y w670.Z 1698 p671 (by decide +kernel)
  have p669 := @prime_of_check n669 n670 w669.X w669.Y w669.Z 1723 p670 (by decide +kernel)
  exact @prime_of_check n668 n669 w668.X w668.Y w668.Z 1768 p669 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p662 : Nat.Prime n662 := by
  have p667 := @prime_of_check n667 n668 w667.X w667.Y w667.Z 1788 p668 (by decide +kernel)
  have p666 := @prime_of_check n666 n667 w666.X w666.Y w666.Z 1793 p667 (by decide +kernel)
  have p665 := @prime_of_check n665 n666 w665.X w665.Y w665.Z 1819 p666 (by decide +kernel)
  have p664 := @prime_of_check n664 n665 w664.X w664.Y w664.Z 1832 p665 (by decide +kernel)
  have p663 := @prime_of_check n663 n664 w663.X w663.Y w663.Z 1860 p664 (by decide +kernel)
  exact @prime_of_check n662 n663 w662.X w662.Y w662.Z 1880 p663 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p656 : Nat.Prime n656 := by
  have p661 := @prime_of_check n661 n662 w661.X w661.Y w661.Z 1887 p662 (by decide +kernel)
  have p660 := @prime_of_check n660 n661 w660.X w660.Y w660.Z 1915 p661 (by decide +kernel)
  have p659 := @prime_of_check n659 n660 w659.X w659.Y w659.Z 1980 p660 (by decide +kernel)
  have p658 := @prime_of_check n658 n659 w658.X w658.Y w658.Z 2007 p659 (by decide +kernel)
  have p657 := @prime_of_check n657 n658 w657.X w657.Y w657.Z 2031 p658 (by decide +kernel)
  exact @prime_of_check n656 n657 w656.X w656.Y w656.Z 2044 p657 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p650 : Nat.Prime n650 := by
  have p655 := @prime_of_check n655 n656 w655.X w655.Y w655.Z 2074 p656 (by decide +kernel)
  have p654 := @prime_of_check n654 n655 w654.X w654.Y w654.Z 2088 p655 (by decide +kernel)
  have p653 := @prime_of_check n653 n654 w653.X w653.Y w653.Z 2112 p654 (by decide +kernel)
  have p652 := @prime_of_check n652 n653 w652.X w652.Y w652.Z 2148 p653 (by decide +kernel)
  have p651 := @prime_of_check n651 n652 w651.X w651.Y w651.Z 2170 p652 (by decide +kernel)
  exact @prime_of_check n650 n651 w650.X w650.Y w650.Z 2189 p651 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p644 : Nat.Prime n644 := by
  have p649 := @prime_of_check n649 n650 w649.X w649.Y w649.Z 2207 p650 (by decide +kernel)
  have p648 := @prime_of_check n648 n649 w648.X w648.Y w648.Z 2232 p649 (by decide +kernel)
  have p647 := @prime_of_check n647 n648 w647.X w647.Y w647.Z 2260 p648 (by decide +kernel)
  have p646 := @prime_of_check n646 n647 w646.X w646.Y w646.Z 2275 p647 (by decide +kernel)
  have p645 := @prime_of_check n645 n646 w645.X w645.Y w645.Z 2296 p646 (by decide +kernel)
  exact @prime_of_check n644 n645 w644.X w644.Y w644.Z 2340 p645 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p638 : Nat.Prime n638 := by
  have p643 := @prime_of_check n643 n644 w643.X w643.Y w643.Z 2386 p644 (by decide +kernel)
  have p642 := @prime_of_check n642 n643 w642.X w642.Y w642.Z 2438 p643 (by decide +kernel)
  have p641 := @prime_of_check n641 n642 w641.X w641.Y w641.Z 2441 p642 (by decide +kernel)
  have p640 := @prime_of_check n640 n641 w640.X w640.Y w640.Z 2510 p641 (by decide +kernel)
  have p639 := @prime_of_check n639 n640 w639.X w639.Y w639.Z 2519 p640 (by decide +kernel)
  exact @prime_of_check n638 n639 w638.X w638.Y w638.Z 2563 p639 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p632 : Nat.Prime n632 := by
  have p637 := @prime_of_check n637 n638 w637.X w637.Y w637.Z 2572 p638 (by decide +kernel)
  have p636 := @prime_of_check n636 n637 w636.X w636.Y w636.Z 2595 p637 (by decide +kernel)
  have p635 := @prime_of_check n635 n636 w635.X w635.Y w635.Z 2620 p636 (by decide +kernel)
  have p634 := @prime_of_check n634 n635 w634.X w634.Y w634.Z 2660 p635 (by decide +kernel)
  have p633 := @prime_of_check n633 n634 w633.X w633.Y w633.Z 2697 p634 (by decide +kernel)
  exact @prime_of_check n632 n633 w632.X w632.Y w632.Z 2702 p633 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p626 : Nat.Prime n626 := by
  have p631 := @prime_of_check n631 n632 w631.X w631.Y w631.Z 2723 p632 (by decide +kernel)
  have p630 := @prime_of_check n630 n631 w630.X w630.Y w630.Z 2751 p631 (by decide +kernel)
  have p629 := @prime_of_check n629 n630 w629.X w629.Y w629.Z 2802 p630 (by decide +kernel)
  have p628 := @prime_of_check n628 n629 w628.X w628.Y w628.Z 2852 p629 (by decide +kernel)
  have p627 := @prime_of_check n627 n628 w627.X w627.Y w627.Z 2864 p628 (by decide +kernel)
  exact @prime_of_check n626 n627 w626.X w626.Y w626.Z 2910 p627 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p620 : Nat.Prime n620 := by
  have p625 := @prime_of_check n625 n626 w625.X w625.Y w625.Z 2942 p626 (by decide +kernel)
  have p624 := @prime_of_check n624 n625 w624.X w624.Y w624.Z 2962 p625 (by decide +kernel)
  have p623 := @prime_of_check n623 n624 w623.X w623.Y w623.Z 3000 p624 (by decide +kernel)
  have p622 := @prime_of_check n622 n623 w622.X w622.Y w622.Z 3038 p623 (by decide +kernel)
  have p621 := @prime_of_check n621 n622 w621.X w621.Y w621.Z 3076 p622 (by decide +kernel)
  exact @prime_of_check n620 n621 w620.X w620.Y w620.Z 3080 p621 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p614 : Nat.Prime n614 := by
  have p619 := @prime_of_check n619 n620 w619.X w619.Y w619.Z 3116 p620 (by decide +kernel)
  have p618 := @prime_of_check n618 n619 w618.X w618.Y w618.Z 3144 p619 (by decide +kernel)
  have p617 := @prime_of_check n617 n618 w617.X w617.Y w617.Z 3161 p618 (by decide +kernel)
  have p616 := @prime_of_check n616 n617 w616.X w616.Y w616.Z 3219 p617 (by decide +kernel)
  have p615 := @prime_of_check n615 n616 w615.X w615.Y w615.Z 3232 p616 (by decide +kernel)
  exact @prime_of_check n614 n615 w614.X w614.Y w614.Z 3293 p615 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p608 : Nat.Prime n608 := by
  have p613 := @prime_of_check n613 n614 w613.X w613.Y w613.Z 3357 p614 (by decide +kernel)
  have p612 := @prime_of_check n612 n613 w612.X w612.Y w612.Z 3390 p613 (by decide +kernel)
  have p611 := @prime_of_check n611 n612 w611.X w611.Y w611.Z 3421 p612 (by decide +kernel)
  have p610 := @prime_of_check n610 n611 w610.X w610.Y w610.Z 3428 p611 (by decide +kernel)
  have p609 := @prime_of_check n609 n610 w609.X w609.Y w609.Z 3440 p610 (by decide +kernel)
  exact @prime_of_check n608 n609 w608.X w608.Y w608.Z 3461 p609 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p602 : Nat.Prime n602 := by
  have p607 := @prime_of_check n607 n608 w607.X w607.Y w607.Z 3494 p608 (by decide +kernel)
  have p606 := @prime_of_check n606 n607 w606.X w606.Y w606.Z 3564 p607 (by decide +kernel)
  have p605 := @prime_of_check n605 n606 w605.X w605.Y w605.Z 3583 p606 (by decide +kernel)
  have p604 := @prime_of_check n604 n605 w604.X w604.Y w604.Z 3613 p605 (by decide +kernel)
  have p603 := @prime_of_check n603 n604 w603.X w603.Y w603.Z 3634 p604 (by decide +kernel)
  exact @prime_of_check n602 n603 w602.X w602.Y w602.Z 3685 p603 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem p601 : Nat.Prime n601 := by
  exact @prime_of_check n601 n602 w601.X w601.Y w601.Z 3695 p602 (by decide +kernel)

theorem entry : Nat.Prime 0x794a6755d0e6986e8e6153196a449d92895329a2fdfe9639ffb85c18c94e7d6a1de8a3878efda47c30d3b86377611a2fe43480a2c85585adb6507e04ee56ed97245790c31acdb0465f81aa9f31c46d4695eaa371d27a1231c8f3263bd4c44f5cc43a5e12c9b7f1c15eabbb9480d26153908f0084c7437f520200877d25cf7ac9f7cfc1971ced6fa21b5fc72bbcd5ac55188f698420ae224474f5e5096b7c209e23b93cdc32f3e2972a42770a3bef64f46193fd22a52b8db7eec7b6dc89105a8bd85db54200b009f1aa813a315f4e0ea63f01d95ccfe438e91592b7c2e16116311aad4188c4973aa70b68ad7aaf579d93c38f03b619c2fd8575fe9ae61bef0f3c07b692fec92af04ad2995ab9a2af34fa976b4efc5e4e7ce4837c61a3d307775467851f19bc7c4fa7d32bf002e92fa49b4fec467ef25288100206dc25861295ad938f92b07c8c786f47d69374942f5f3667096fe1f79075841b7ec1dc919129c90be6c04502414be2d0a00d1fa22e16c862e33614654c8afcff05c8f426032e7189e166db8cc6752ff2d422cee8802e7179cc63640fb38b7ca70ed313e3ef1c29f45170dafa880574c503aa6f6927f76077a8ba0766855c3c965bf44afb8dd24fc3b032643a013801f2657307a211341c38f := p601
end PrimeStep.Tail601

theorem OMA.solution : OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 := PrimeStep.Tail601.entry
