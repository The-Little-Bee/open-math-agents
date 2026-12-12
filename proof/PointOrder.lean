import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option

/-!
A coarse point count suffices for the PRIMO chains used in the two finite
bands of A234451. The hypothesis on reduction of the point at each prime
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

/-- The form used by a PRIMO elliptic step. The cofactor s can be composite.
The two scalar-multiplication facts over the residue fields still need to
be certified from the projective arithmetic performed modulo n. -/
theorem prime_of_ecpp_step {n r s : ℕ} (hn : 1 < n) (hr : r.Prime)
    (large : 4 * n < (r - 1)^2)
    (reduce : ∀ p : ℕ, [_hp : Fact p.Prime] → p ∣ n → p^2 ≤ n →
      ∃ (W : Affine (ZMod p)) (P : W.Point), s • P ≠ 0 ∧ (r*s) • P = 0) :
    n.Prime := by
  refine prime_of_point_order hn hr large ?_
  intro p hp hdiv hsmall
  obtain ⟨W, P, hne, hz⟩ := reduce p hdiv hsmall
  exact ⟨W, s • P, hne, (mul_smul r s P).symm.trans hz⟩

end TotientCert

#print axioms TotientCert.finite_point_bound
#print axioms TotientCert.prime_of_point_order
#print axioms TotientCert.prime_of_ecpp_step
