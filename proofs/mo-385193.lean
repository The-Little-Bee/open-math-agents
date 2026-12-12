import OMAStatements.S_mo_385193
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.MeanValue

section
namespace DyadicCertificate

/-- The sign-safe integer ceiling in the independent checker. -/
def ceilQuot (n d : ℤ) : ℤ := -((-n) / d)

theorem floorQuot_le (n : ℤ) {d : ℤ} (hd : 0 < d) :
    ((n / d : ℤ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).2
  exact_mod_cast (Int.ediv_mul_le n (by omega : d ≠ 0))

theorem le_ceilQuot (n : ℤ) {d : ℤ} (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ (ceilQuot n d : ℝ) := by
  have h := neg_le_neg (floorQuot_le (-n) hd)
  simpa [ceilQuot, neg_div] using h

/-- Directed rounding is valid also when the numerator is negative. -/
theorem scaled_bounds (n : ℤ) {d s : ℤ} (hd : 0 < d) (hs : 0 < s) :
    ((n / d : ℤ) : ℝ) / s ≤ ((n : ℝ) / d) / s ∧
      ((n : ℝ) / d) / s ≤ (ceilQuot n d : ℝ) / s := by
  have h : (0 : ℝ) ≤ s := by exact_mod_cast hs.le
  exact ⟨div_le_div_of_nonneg_right (floorQuot_le n hd) h,
    div_le_div_of_nonneg_right (le_ceilQuot n hd) h⟩

/-- Bounds used in the repeated-square-root stage of dyadic exponentiation. -/
def ceilSqrt (n : ℕ) : ℕ := n.sqrt + if n.sqrt * n.sqrt < n then 1 else 0

theorem sqrt_bounds (n : ℕ) :
    (n.sqrt : ℝ) ≤ Real.sqrt n ∧ Real.sqrt n ≤ (ceilSqrt n : ℝ) := by
  have hl : n.sqrt ^ 2 ≤ n := Nat.sqrt_le' n
  have hu : n < (n.sqrt + 1)^2 := Nat.lt_succ_sqrt' n
  have hL : (n.sqrt : ℝ)^2 ≤ n := by exact_mod_cast hl
  have hU : (n : ℝ) < ((n.sqrt : ℝ)+1)^2 := by exact_mod_cast hu
  have hs := Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  have hn := Real.sqrt_nonneg (n : ℝ)
  have hq := Nat.cast_nonneg n.sqrt (α := ℝ)
  constructor
  · nlinarith
  · unfold ceilSqrt
    split_ifs with h
    · push_cast
      nlinarith
    · have heq : n = n.sqrt^2 := by simpa [sq] using (le_antisymm (le_of_not_gt h) (Nat.sqrt_le n))
      have heq' : (n : ℝ) = (n.sqrt : ℝ)^2 := by exact_mod_cast heq
      simp only [add_zero]
      nlinarith

/-- With scale s, floor/ceiling of xy/s enclose the product. -/
theorem mul_bounds (x y : ℤ) {s : ℤ} (hs : 0 < s) :
    (((x*y)/s : ℤ) : ℝ)/s ≤ ((x : ℝ)/s)*((y : ℝ)/s) ∧
      ((x : ℝ)/s)*((y : ℝ)/s) ≤ (ceilQuot (x*y) s : ℝ)/s := by
  have h := scaled_bounds (x*y) hs hs
  have he : (((x*y : ℤ) : ℝ)/s)/s = ((x : ℝ)/s)*((y : ℝ)/s) := by
    push_cast
    ring
  rwa [he] at h

/-- With scale s, floor/ceiling of xs/y enclose the quotient. -/
theorem div_bounds (x : ℤ) {y s : ℤ} (hy : 0 < y) (hs : 0 < s) :
    (((x*s)/y : ℤ) : ℝ)/s ≤ ((x : ℝ)/s)/((y : ℝ)/s) ∧
      ((x : ℝ)/s)/((y : ℝ)/s) ≤ (ceilQuot (x*s) y : ℝ)/s := by
  have h := scaled_bounds (x*s) hy hs
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  have he : (((x*s : ℤ) : ℝ)/y)/s = ((x : ℝ)/s)/((y : ℝ)/s) := by
    push_cast
    field_simp
  rwa [he] at h

end DyadicCertificate
end

section
namespace DyadicCertificate

def lowerRoot (s x : ℕ) := (x*s).sqrt
def upperRoot (s x : ℕ) := ceilSqrt (x*s)

private theorem sqrt_scale {s : ℕ} (hs : 0 < s) (x : ℕ) :
    Real.sqrt (x*s : ℝ)/(s : ℝ) = Real.sqrt ((x : ℝ)/s) := by
  have sp : (0 : ℝ) < s := by exact_mod_cast hs
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
  have hsqs := Real.sq_sqrt sp.le
  have hroot := Real.sqrt_pos.2 sp
  field_simp
  rw [hsqs]

theorem root_step {s lo hi : ℕ} (hs : 0 < s) {x : ℝ}
    (hl : (lo : ℝ)/s ≤ x) (hu : x ≤ (hi : ℝ)/s) :
    (lowerRoot s lo : ℝ)/s ≤ Real.sqrt x ∧ Real.sqrt x ≤ (upperRoot s hi : ℝ)/s := by
  have sp : (0 : ℝ) < s := by exact_mod_cast hs
  have l := div_le_div_of_nonneg_right (sqrt_bounds (lo*s)).1 sp.le
  have u := div_le_div_of_nonneg_right (sqrt_bounds (hi*s)).2 sp.le
  push_cast at l u
  rw [sqrt_scale hs lo] at l
  rw [sqrt_scale hs hi] at u
  exact ⟨l.trans (Real.sqrt_le_sqrt hl), (Real.sqrt_le_sqrt hu).trans u⟩

def roots (root : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 => root (roots root x j)

/-- After j downward or upward integer square roots the interval encloses
    x raised to exactly 1/2^j. Covers the first loop in the checker. -/
theorem repeated_roots {s lo hi : ℕ} (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x)
    (hl : (lo : ℝ)/s ≤ x) (hu : x ≤ (hi : ℝ)/s) (j : ℕ) :
    (roots (lowerRoot s) lo j : ℝ)/s ≤ x^((1/2 : ℝ)^j) ∧
      x^((1/2 : ℝ)^j) ≤ (roots (upperRoot s) hi j : ℝ)/s := by
  induction j with
  | zero => simpa [roots] using And.intro hl hu
  | succ j ih =>
    have step := root_step hs ih.1 ih.2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx, ← pow_succ] at step
    exact step

end DyadicCertificate
end

section
namespace DyadicCertificate

/-- Endpoints measured in integer units of the fixed scale. -/
structure IntRange where
  lo : ℤ
  hi : ℤ

def Covers (s : ℤ) (r : IntRange) (x : ℝ) : Prop :=
  0 ≤ r.lo ∧ 0 ≤ x ∧ (r.lo : ℝ)/s ≤ x ∧ x ≤ (r.hi : ℝ)/s

def mulRange (s : ℤ) (u v : IntRange) : IntRange :=
  ⟨u.lo*v.lo/s, ceilQuot (u.hi*v.hi) s⟩

theorem mulRange_covers {s : ℤ} (hs : 0 < s) {u v : IntRange} {x y : ℝ}
    (hx : Covers s u x) (hy : Covers s v y) :
    Covers s (mulRange s u v) (x*y) := by
  rcases hx with ⟨hul,hx,hux,hxu⟩
  rcases hy with ⟨hvl,hy,hvy,hyv⟩
  have hs' : 0 ≤ (s : ℝ) := by exact_mod_cast hs.le
  have hul' : 0 ≤ (u.lo : ℝ)/s := div_nonneg (by exact_mod_cast hul) hs'
  have hvl' : 0 ≤ (v.lo : ℝ)/s := div_nonneg (by exact_mod_cast hvl) hs'
  exact ⟨Int.ediv_nonneg (mul_nonneg hul hvl) hs.le, mul_nonneg hx hy,
    (mul_bounds u.lo v.lo hs).1.trans (mul_le_mul hux hvy hvl' hx),
    (mul_le_mul hxu hyv hy (hx.trans hxu)).trans (mul_bounds u.hi v.hi hs).2⟩

/-- Binary exponentiation with directed rounding and an accumulator. -/
def powLoop (s : ℤ) (n : ℕ) (x acc : IntRange) : IntRange :=
  if h : n = 0 then acc else
    powLoop s (n/2) (mulRange s x x)
      (if n%2 = 0 then acc else mulRange s acc x)
termination_by n
decreasing_by omega

private theorem power_halve (n : ℕ) (z x : ℝ) :
    (if n%2=0 then z else z*x)*(x*x)^(n/2) = z*x^n := by
  rw [← sq, ← pow_mul]
  split_ifs with h
  · rw [show 2*(n/2)=n by omega]
  · rw [mul_assoc, ← pow_succ', show 2*(n/2)+1=n by omega]

theorem powLoop_covers {s : ℤ} (hs : 0 < s) (n : ℕ) {u v : IntRange} {x z : ℝ}
    (hu : Covers s u x) (hv : Covers s v z) :
    Covers s (powLoop s n u v) (z*x^n) := by
  induction n using Nat.strong_induction_on generalizing x z u v with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      simpa [powLoop] using hv
    · rw [powLoop, dif_neg hz]
      have hhalf : n/2 < n := by omega
      have hu' := mulRange_covers hs hu hu
      have hv' : Covers s (if n%2=0 then v else mulRange s v u)
          (if n%2=0 then z else z*x) := by
        split_ifs
        · exact hv
        · exact mulRange_covers hs hv hu
      simpa only [power_halve] using ih (n/2) hhalf hu' hv'

/-- Dyadic rational power, obtained by directed roots then binary powering. -/
def dyadicRange (s x j n : ℕ) : IntRange :=
  let base := IntRange.mk (roots (lowerRoot s) x j) (roots (upperRoot s) x j)
  powLoop s n base ⟨s,s⟩

theorem dyadicRange_covers {s : ℕ} (hs : 0 < s) (x j n : ℕ) :
    Covers s (dyadicRange s x j n) (((x : ℝ)/s)^((1/2 : ℝ)^j * n)) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hx : 0 ≤ (x : ℝ)/s := div_nonneg (Nat.cast_nonneg _) hs'.le
  have hr := repeated_roots (lo:=x) (hi:=x) hs hx le_rfl le_rfl j
  have hbase : Covers (s : ℤ)
      ⟨roots (lowerRoot s) x j, roots (upperRoot s) x j⟩
      (((x : ℝ)/s)^((1/2 : ℝ)^j)) := by
    exact ⟨Int.natCast_nonneg _, Real.rpow_nonneg hx _,
      by simpa using hr.1, by simpa using hr.2⟩
  have hid : Covers (s : ℤ) ⟨s,s⟩ 1 := by simp [Covers, hs'.ne']
  have whole := powLoop_covers (s := (s : ℤ)) (by exact_mod_cast hs) n hbase hid
  rw [Real.rpow_mul hx, Real.rpow_natCast]
  simpa only [dyadicRange, one_mul] using whole

end DyadicCertificate
end

section
namespace DyadicCertificate.ExactBoxes

def S : ℤ := 2^64
def H := S/2
def mul (a b : ℤ) := a*b/S
def mulu (a b : ℤ) := ceilQuot (a*b) S
def div (a b : ℤ) := a*S/b
def divu (a b : ℤ) := ceilQuot (a*S) b

def power (x p : ℤ) : IntRange :=
  let g := Nat.gcd p.toNat S.toNat
  dyadicRange S.toNat x.toNat (S.toNat/g).log2 (p.toNat/g)
def lo (x p : ℤ) := (power x p).lo
def hi (x p : ℤ) := (power x p).hi

structure Span where
  left : ℤ
  right : ℤ
  deriving Repr

structure Box where
  p : Span
  a : Span
  b : Span
  deriving Repr

def uBounds (p : ℤ) : Span :=
  let rad := ((p+S)^2+4*p*S).toNat
  ⟨div (2*S) (p+S+ceilSqrt rad), divu (2*S) (p+S+rad.sqrt)⟩

structure Params where
  l : ℤ
  h : ℤ
  m : ℤ
  k : ℤ

def params (P Q : ℤ) : Params :=
  let l := (uBounds Q).left
  let h := (uBounds P).right
  let m := max (lo H Q / 2) (div (mul l (lo (S-l) Q)) (S+l))
  ⟨l,h,m,div m (S-2*m)⟩

def branchBounds (P : ℤ) (t : Params) (v : Span) : ℤ × ℤ :=
  let branch (z : ℤ) :=
    let e := if 0 ≤ z then v.right else v.left
    ceilQuot (e*z) (S-e)
  (branch (hi (S-v.left) P-2*t.m), branch (hi (S-v.left-t.k) P-t.m))

def gapOK (P Q K : ℤ) (t : Params) (v : Span) (b1 : ℤ) : Bool :=
  let x := min v.left t.l
  let y := max v.right t.h
  let deriv := S+P+mul P (x+t.l)
  let c := div (mul (lo (S-y) (Q-S)) deriv) (mulu (S+y) (S+y)) / 2
  let c' := mul c (div (S+v.left) (S-v.left))
  let dist := max (abs (v.right-t.l)) (abs (v.left-t.h))
  decide (K ≤ c' ∧ mulu K (mulu dist dist) ≤ t.m-b1)

inductive Leaf where | diagonal | direct | endpoint | quadratic
  deriving DecidableEq, Repr, Inhabited

def Valid (z : Box) : Prop :=
  2*S ≤ z.p.left ∧ z.p.left ≤ z.p.right ∧ z.p.right ≤ 17*S ∧
  0 ≤ z.a.left ∧ z.a.left ≤ z.a.right ∧ z.a.right ≤ H ∧
  0 ≤ z.b.left ∧ z.b.left ≤ z.b.right ∧ z.b.right ≤ H

instance (z : Box) : Decidable (Valid z) := by unfold Valid; infer_instance

/-- The four leaf predicates. none requests a split. -/
def classifyCore (z : Box) : Option Leaf := Id.run do
  let P := z.p.left
  let Q := z.p.right
  if z.b.right ≤ z.a.left then return some .diagonal
  let t := params P Q
  let d := z.b.right-z.a.left
  let (aa,ab) := branchBounds P t z.a
  let (ba,bb) := branchBounds P t z.b
  if hi d P + max aa ab + max ba bb ≤ 2*t.m then return some .direct
  if z.a.right < z.b.left ∧ S-2*t.m ≤ mul P (lo (z.b.left-z.a.right) (Q-S)) ∧
      hi z.b.right P + bb ≤ 2*t.m then return some .endpoint
  let K := 2*hi d (P-2*S)
  if gapOK P Q K t z.a ab && gapOK P Q K t z.b bb then return some .quadratic
  return none

def classify (z : Box) : Option Leaf := if Valid z then classifyCore z else none

theorem valid_of_accepted {z : Box} (h : (classify z).isSome = true) : Valid z := by
  by_contra hv
  simp [classify, hv] at h

def cut (z : Span) : Span × Span :=
  let mid := (z.left+z.right)/2
  (⟨z.left,mid⟩,⟨mid,z.right⟩)

def splitBox (z : Box) : Box × Box :=
  let pw := (z.p.right-z.p.left)*S/(z.p.left*5)
  let aw := z.a.right-z.a.left
  let bw := z.b.right-z.b.left
  if aw ≤ pw ∧ bw ≤ pw then
    let t := cut z.p
    (⟨t.1,z.a,z.b⟩,⟨t.2,z.a,z.b⟩)
  else if bw ≤ aw then
    let t := cut z.a
    (⟨z.p,t.1,z.b⟩,⟨z.p,t.2,z.b⟩)
  else
    let t := cut z.b
    (⟨z.p,z.a,t.1⟩,⟨z.p,z.a,t.2⟩)

def verify (fuel : ℕ) (z : Box) : Bool :=
  if (classify z).isSome then true else
  match fuel with
  | 0 => false
  | n+1 => verify n (splitBox z).1 && verify n (splitBox z).2

def Span.Has (z : Span) (x : ℝ) := (z.left : ℝ)/S ≤ x ∧ x ≤ (z.right : ℝ)/S
def Box.Has (z : Box) (p a b : ℝ) := z.p.Has p ∧ z.a.Has a ∧ z.b.Has b

theorem cut_covers (z : Span) {x : ℝ} (hx : z.Has x) :
    (cut z).1.Has x ∨ (cut z).2.Has x := by
  rcases le_total x ((((z.left+z.right)/2 : ℤ) : ℝ)/S) with h|h
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨h,hx.2⟩

theorem split_covers (z : Box) {p a b : ℝ} (h : z.Has p a b) :
    (splitBox z).1.Has p a b ∨ (splitBox z).2.Has p a b := by
  dsimp only [splitBox]
  split_ifs
  · rcases cut_covers _ h.1 with h'|h'
    · exact Or.inl ⟨h',h.2⟩
    · exact Or.inr ⟨h',h.2⟩
  · rcases cut_covers _ h.2.1 with h'|h'
    · exact Or.inl ⟨h.1,h',h.2.2⟩
    · exact Or.inr ⟨h.1,h',h.2.2⟩
  · rcases cut_covers _ h.2.2 with h'|h'
    · exact Or.inl ⟨h.1,h.2.1,h'⟩
    · exact Or.inr ⟨h.1,h.2.1,h'⟩

theorem verify_sound {goal : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ z : Box, (classify z).isSome = true →
      ∀ p a b, z.Has p a b → goal p a b) (fuel : ℕ) (z : Box)
    (ok : verify fuel z = true) {p a b : ℝ} (hx : z.Has p a b) : goal p a b := by
  induction fuel generalizing z with
  | zero =>
    have ht : (classify z).isSome = true := by simpa [verify] using ok
    exact hleaf z ht p a b hx
  | succ n ih =>
    by_cases ht : (classify z).isSome = true
    · exact hleaf z ht p a b hx
    · simp [verify, ht] at ok
      rcases split_covers z hx with h|h
      · exact ih _ ok.1 h
      · exact ih _ ok.2 h

def root : Box := ⟨⟨2*S,17*S⟩,⟨0,H⟩,⟨0,H⟩⟩

end DyadicCertificate.ExactBoxes
end

section
namespace DyadicCertificate.ExactBoxes

def DirectTest (z : Box) : Prop :=
  let t := params z.p.left z.p.right
  let U := branchBounds z.p.left t
  hi (z.b.right-z.a.left) z.p.left + max (U z.a).1 (U z.a).2 +
    max (U z.b).1 (U z.b).2 ≤ 2*t.m

def EndpointTest (z : Box) : Prop :=
  let t := params z.p.left z.p.right
  z.a.right < z.b.left ∧
    S-2*t.m ≤ mul z.p.left (lo (z.b.left-z.a.right) (z.p.right-S)) ∧
    hi z.b.right z.p.left + (branchBounds z.p.left t z.b).2 ≤ 2*t.m

def QuadraticTest (z : Box) : Prop :=
  let t := params z.p.left z.p.right
  let K := 2*hi (z.b.right-z.a.left) (z.p.left-2*S)
  gapOK z.p.left z.p.right K t z.a (branchBounds z.p.left t z.a).2 = true ∧
  gapOK z.p.left z.p.right K t z.b (branchBounds z.p.left t z.b).2 = true

theorem accepted_cases {z : Box} (h : (classify z).isSome = true) :
    z.b.right ≤ z.a.left ∨ DirectTest z ∨ EndpointTest z ∨ QuadraticTest z := by
  by_cases h₁ : z.b.right ≤ z.a.left
  · exact Or.inl h₁
  by_cases h₂ : DirectTest z
  · exact Or.inr (Or.inl h₂)
  by_cases h₃ : EndpointTest z
  · exact Or.inr (Or.inr (Or.inl h₃))
  right; right; right
  have hv := valid_of_accepted h
  dsimp [DirectTest] at h₂
  dsimp [EndpointTest] at h₃
  by_contra hn
  dsimp only [QuadraticTest] at hn
  simp only [classify, if_pos hv, classifyCore, if_neg h₁, if_neg h₂, if_neg h₃,
    Bool.and_eq_true, if_neg hn] at h
  contradiction

theorem root_covers {p a b : ℝ} (hp : 2 ≤ p) (hq : p ≤ 17)
    (ha : a ∈ Set.Icc (0:ℝ) (1/2)) (hb : b ∈ Set.Icc (0:ℝ) (1/2)) :
    root.Has p a b := by
  norm_num [root, Box.Has, Span.Has, H, S] <;> exact ⟨⟨hp,hq⟩,ha,hb⟩

end DyadicCertificate.ExactBoxes
end

section
namespace OMA.S_mo_385193
open scoped BigOperators

theorem threeLevels_admissible {x q : ℝ} (hx : x ∈ Set.Icc (1/2 : ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) : Admissible (threeLevels x q) := by
  classical
  let w := threeLevels x q
  let s : Finset ℝ := {1, x, 1-x}
  have form (y : ℝ) : w y = (if 1=y then q else 0) +
        (if x=y then (1-q)*x else 0) + (if 1-x=y then (1-q)*(1-x) else 0) := by
    simp only [w, threeLevels, Finsupp.add_apply, Finsupp.single_apply]
  have sub : w.support ⊆ s := by
    intro y hy
    by_contra hn
    have hf : w y = 0 := by
      rw [form]
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hn
      push Not at hn
      simp [Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2]
    exact Finsupp.mem_support_iff.mp hy hf
  obtain ⟨hx0,hx1⟩ := hx
  obtain ⟨hq0,hq1⟩ := hq
  change Admissible w
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    rw [form]
    split_ifs <;> nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hx1),
      mul_nonneg (sub_nonneg.mpr hq1) (show 0 ≤ x by linarith)]
  · intro y hy
    have h := sub hy
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> constructor <;> linarith
  · calc
      ∑ y ∈ w.support, w y = ∑ y ∈ s, w y := Finset.sum_subset sub
        (fun y _ hy => Finsupp.notMem_support_iff.mp hy)
      _ = 1 := by
        simp_rw [form]
        simp only [Finset.sum_add_distrib]
        simp [s, Finset.sum_ite_eq] <;> ring
  · intro y hy
    obtain ⟨hy0,hy1⟩ := hy
    have hlow : 1-x ≠ y := by linarith
    have hhigh : x ≠ 1-y := by linarith
    have hone : 1 ≠ 1-y := by linarith
    have href : 1-x = 1-y ↔ x=y := by constructor <;> intro h <;> linarith
    simp only [form y, form (1-y), if_neg hlow, if_neg hhigh, if_neg hone, href]
    by_cases he : 1=y
    · subst y
      by_cases hx : x=1 <;> simp [hx] 
    · by_cases hx : x=y
      · subst x
        simp [he] <;> constructor <;> ring
      · simp [he, hx]

end OMA.S_mo_385193
end

section
namespace OMA.S_mo_385193

noncomputable section
open scoped Classical

private abbrev hLaw := threeLevels (1 / 2) (1 / 2)

private theorem hLaw_apply (y : ℝ) :
    hLaw y = if y = 1/2 ∨ y = 1 then 1/2 else 0 := by
  classical
  have e : 1 - (1 / 2 : ℝ) = 1/2 := by norm_num
  by_cases hh : y = 1/2
  · subst y
    norm_num [hLaw, threeLevels, Finsupp.single_apply, e]
  by_cases ho : y = 1
  · subst y
    norm_num [hLaw, threeLevels, Finsupp.single_apply, e]
  simp only [hLaw, threeLevels, Finsupp.add_apply, Finsupp.single_apply, e,
    if_neg (Ne.symm hh), if_neg (Ne.symm ho), hh, ho, false_or, if_false,
    add_zero]

private theorem hLaw_support : hLaw.support = {(1/2 : ℝ), 1} := by
  classical
  ext y
  simp only [Finsupp.mem_support_iff, hLaw_apply, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

theorem halfCandidate_admissible :
    Admissible (threeLevels (1 / 2) (1 / 2)) := by
  classical
  change Admissible hLaw
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    rw [hLaw_apply]
    split_ifs <;> norm_num
  · intro y hy
    rw [hLaw_support, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> norm_num [Set.mem_Icc]
  · rw [hLaw_support]
    norm_num [hLaw_apply, Finset.sum_insert]
  · intro y hy
    obtain ⟨hyl, hyu⟩ := hy
    by_cases ho : y = 1
    · subst y
      norm_num [hLaw_apply]
    · have hh : y ≠ 1/2 := ne_of_gt hyl
      have hc : 1-y ≠ 1/2 := by linarith
      have hz : 1-y ≠ 1 := by linarith
      simp only [hLaw_apply, ho, hh, hc, hz, false_or, if_false, add_zero, mul_zero,
        and_self]

private theorem below_half : below hLaw (1/2) = 0 := by
  classical
  rw [below, hLaw_support]
  norm_num [Finset.filter_insert, Finset.filter_singleton, hLaw_apply]

private theorem below_one : below hLaw 1 = 1/2 := by
  classical
  rw [below, hLaw_support]
  norm_num [Finset.filter_insert, Finset.filter_singleton, hLaw_apply]

theorem halfCandidate_spread (p : ℝ) :
    spread p (threeLevels (1/2) (1/2)) = (1/2 : ℝ)^p := by
  classical
  change spread p hLaw = _
  unfold spread
  rw [hLaw_support]
  norm_num [Finset.sum_insert, overlap, below_half, below_one, hLaw_apply,
    max_def, min_def] <;> ring


end
end OMA.S_mo_385193
end

section
namespace OMA.S_mo_385193

/-- With half the mass at 1, the other two atoms pair entirely with 1. -/
private theorem halfMass_interior {a p : ℝ} (ha : 0 < a) (hb : a < 1/2) (hp : 0 < p) :
    spread p (threeLevels (1-a) (1/2)) = a * (1-a)^p + (1-a)*a^p := by
  classical
  let w := threeLevels (1-a) (1/2)
  let m := a/2
  let n := (1-a)/2
  have hd : 0 < 1+a := by linarith
  have hm : 0 < m := by dsimp [m]; positivity
  have hn : 0 < n := by dsimp [n]; linarith
  have hmn : m + n = 1/2 := by dsimp [m,n]; ring
  have h1 : a < 1-a := by linarith
  have h2 : 1-a < 1 := by linarith
  have h3 : a < 1 := h1.trans h2
  have hlow (y : ℝ) : w y =
      (if 1=y then 1/2 else 0) + (if 1-a=y then n else 0) + (if a=y then m else 0) := by
    have hk : (1-(1/2:ℝ)) * (1-a) = n := by dsimp [n]; ring
    have hl : (1-(1/2:ℝ)) * a = m := by dsimp [m]; ring
    simp only [w, threeLevels, Finsupp.add_apply, Finsupp.single_apply,
      sub_sub_cancel, hk, hl, m]
  have wa : w a = m := by simp [hlow, h3.ne', h1.ne']
  have wb : w (1-a) = n := by simp [hlow, h2.ne', h1.ne]
  have wc : w 1 = 1/2 := by simp [hlow, h2.ne, h3.ne]
  have hs : w.support = {a, 1-a, 1} := by
    ext y
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases h : y = a
    · subst y; simp [wa, hm.ne']
    by_cases h' : y = 1-a
    · subst y; simp [wb, hn.ne']
    by_cases h'' : y = 1
    · subst y; norm_num [wc]
    simp [hlow, h, h', h'', Ne.symm h, Ne.symm h', Ne.symm h'']
  have ba : below w a = 0 := by
    simp [below, hs, Finset.filter_insert, Finset.filter_singleton, h1.not_gt, h3.not_gt]
  have bb : below w (1-a) = m := by
    simp [below, hs, Finset.filter_insert, Finset.filter_singleton, h1, h2.not_gt, wa]
  have bc : below w 1 = m+n := by
    simp [below, hs, Finset.filter_insert, Finset.filter_singleton, h2, h3, h1.ne, wa, wb]
  have calcO (x y u : ℝ)
      (hx : x = a ∨ x = 1-a ∨ x = 1)
      (hy : y = a ∨ y = 1-a ∨ y = 1)
      (hu : u = if x=a ∧ y=1 ∨ x=1 ∧ y=a then m else if x=1-a ∧ y=1 ∨ x=1 ∧ y=1-a then n else 0) :
      overlap w x y = u := by
    subst u
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp only [overlap, ba, bb, bc, wa, wb, h1.ne, h1.ne', h2.ne, h2.ne',
        h3.ne, h3.ne', eq_self, and_self, false_and, and_false, or_false,
        false_or, if_false, if_true, min_def, max_def] <;>
      split_ifs <;> linarith
  have O (x y : ℝ) (hx : x = a ∨ x = 1-a ∨ x = 1) (hy : y = a ∨ y = 1-a ∨ y = 1) :=
    calcO x y _ hx hy rfl
  change spread p w = _
  simp only [spread, hs, Finset.sum_insert (by simp [h1.ne,h3.ne] : a ∉ ({1-a,1} : Finset ℝ)),
    Finset.sum_insert (by simp [h2.ne] : 1-a ∉ ({1} : Finset ℝ)), Finset.sum_singleton]
  simp [O, h1.ne, h1.ne', h2.ne, h2.ne', h3.ne, h3.ne',
    abs_of_neg (sub_neg.mpr h3), abs_of_pos (sub_pos.mpr h3),
    Real.zero_rpow hp.ne', m, n, abs_of_pos ha, abs_of_nonneg ha.le] <;> ring

theorem halfMass_spread {a p : ℝ} (ha : a ∈ Set.Icc (0:ℝ) (1/2))
    (hp : 0 < p) : spread p (threeLevels (1-a) (1/2)) =
      a * (1-a)^p + (1-a)*a^p := by
  classical
  obtain ⟨h0, h1⟩ := ha
  rcases h0.eq_or_lt with h | h
  · subst a
    have w : threeLevels (1-(0:ℝ)) (1/2) = Finsupp.single 1 1 := by
      ext z
      by_cases hz : (1:ℝ) = z
      · subst z
        norm_num [threeLevels, Finsupp.single_apply]
      · norm_num [threeLevels, Finsupp.single_apply, hz]
    rw [w]
    norm_num [spread, Finsupp.support_single_ne_zero, Real.zero_rpow hp.ne']
  rcases h1.eq_or_lt with h2 | h2
  · subst a
    have hs := halfCandidate_spread p
    norm_num at hs ⊢
    convert hs using 1 <;> ring
  exact halfMass_interior h h2 hp


end OMA.S_mo_385193
end

section
namespace OMA.S_mo_385193

/-- The second extremal candidate has the same mass at its lowest and highest levels. -/
theorem balancedCandidate_spread {a p : ℝ} (ha : 0 < a) (hb : a < 1/2) (hp : 0 < p) :
    spread p (threeLevels (1-a) (a/(1+a))) = 2 * a * (1-a)^p / (1+a) := by
  classical
  let w := threeLevels (1-a) (a/(1+a))
  let m := a/(1+a)
  let n := (1-a)/(1+a)
  have hd : 0 < 1+a := by linarith
  have hm : 0 < m := div_pos ha hd
  have hn : 0 < n := div_pos (by linarith) hd
  have hmn : m + n + m = 1 := by dsimp [m,n]; field_simp [hd.ne'] <;> ring
  have h1 : a < 1-a := by linarith
  have h2 : 1-a < 1 := by linarith
  have h3 : a < 1 := h1.trans h2
  have hlow (y : ℝ) : w y =
      (if 1=y then m else 0) + (if 1-a=y then n else 0) + (if a=y then m else 0) := by
    have hk : (1-a/(1+a)) * (1-a) = n := by dsimp [n]; field_simp [hd.ne'] <;> ring
    have hl : (1-a/(1+a)) * a = m := by dsimp [m]; field_simp [hd.ne'] <;> ring
    simp only [w, threeLevels, Finsupp.add_apply, Finsupp.single_apply,
      sub_sub_cancel, hk, hl, m]
  have wa : w a = m := by simp [hlow, h3.ne', h1.ne']
  have wb : w (1-a) = n := by simp [hlow, h2.ne', h1.ne]
  have wc : w 1 = m := by simp [hlow, h2.ne, h3.ne]
  have hs : w.support = {a, 1-a, 1} := by
    ext y
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases h : y = a
    · subst y; simp [wa, hm.ne']
    by_cases h' : y = 1-a
    · subst y; simp [wb, hn.ne']
    by_cases h'' : y = 1
    · subst y; simp [wc, hm.ne']
    simp [hlow, h, h', h'', Ne.symm h, Ne.symm h', Ne.symm h'']
  have ba : below w a = 0 := by
    simp [below, hs, Finset.filter_insert, Finset.filter_singleton, h1.not_gt, h3.not_gt]
  have bb : below w (1-a) = m := by
    simp [below, hs, Finset.filter_insert, Finset.filter_singleton, h1, h2.not_gt, wa]
  have bc : below w 1 = m+n := by
    simp [below, hs, Finset.filter_insert, Finset.filter_singleton, h2, h3, h1.ne, wa, wb]
  have calcO (x y u : ℝ)
      (hx : x = a ∨ x = 1-a ∨ x = 1)
      (hy : y = a ∨ y = 1-a ∨ y = 1)
      (hu : u = if x=a ∧ y=1 ∨ x=1 ∧ y=a then m else if x=1-a ∧ y=1-a then n else 0) :
      overlap w x y = u := by
    subst u
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp only [overlap, ba, bb, bc, wa, wb, h1.ne, h1.ne', h2.ne, h2.ne',
        h3.ne, h3.ne', eq_self, and_self, false_and, and_false, or_false,
        false_or, if_false, if_true, min_def, max_def] <;>
      split_ifs <;> linarith
  have O (x y : ℝ) (hx : x = a ∨ x = 1-a ∨ x = 1) (hy : y = a ∨ y = 1-a ∨ y = 1) :=
    calcO x y _ hx hy rfl
  change spread p w = _
  simp only [spread, hs, Finset.sum_insert (by simp [h1.ne,h3.ne] : a ∉ ({1-a,1} : Finset ℝ)),
    Finset.sum_insert (by simp [h2.ne] : 1-a ∉ ({1} : Finset ℝ)), Finset.sum_singleton]
  simp [O, h1.ne, h1.ne', h2.ne, h2.ne', h3.ne, h3.ne',
    abs_of_neg (sub_neg.mpr h3), abs_of_pos (sub_pos.mpr h3),
    Real.zero_rpow hp.ne', m] <;> ring


end OMA.S_mo_385193
end

section
namespace OMA.S_mo_385193

noncomputable section

def balancedScore (p a : ℝ) : ℝ := 2*a*(1-a)^p/(1+a)
def halfMassScore (p a : ℝ) : ℝ := a*(1-a)^p+(1-a)*a^p

theorem candidateScores_attained {p : ℝ} (hp : 0 < p) :
    ∃ x ∈ Set.Icc (1/2:ℝ) 1, ∃ q ∈ Set.Icc (0:ℝ) 1,
      Admissible (threeLevels x q) ∧
      ∀ b ∈ Set.Icc (0:ℝ) (1/2), max (balancedScore p b) (halfMassScore p b)
        ≤ spread p (threeLevels x q) := by
  let s := Set.Icc (0:ℝ) (1/2)
  let f := fun a : ℝ => max (balancedScore p a) (halfMassScore p a)
  have hc : ContinuousOn f s := by
    have hn : ∀ t ∈ s, (1+t:ℝ) ≠ 0 := fun t ht => by
      have h := ht.1
      linarith
    dsimp only [f, balancedScore, halfMassScore]
    have hI : ContinuousOn (fun a : ℝ => a) s := continuous_id.continuousOn
    have hsub : ContinuousOn (fun a : ℝ => 1-a) s := continuousOn_const.sub hI
    have hpI : ContinuousOn (fun a : ℝ => a^p) s := (Real.continuous_rpow_const hp.le).continuousOn
    have hpSub : ContinuousOn (fun a : ℝ => (1-a)^p) s :=
      (Real.continuous_rpow_const hp.le).comp_continuousOn hsub
    exact (((continuousOn_const.mul hI).mul hpSub).div (continuousOn_const.add hI) hn).sup
      ((hI.mul hpSub).add (hsub.mul hpI))
  obtain ⟨a, ha, hm⟩ := isCompact_Icc.exists_isMaxOn (show s.Nonempty from
    ⟨0, by norm_num [s]⟩) hc
  obtain ⟨h0,h1⟩ := ha
  have hx : 1-a ∈ Set.Icc (1/2:ℝ) 1 := ⟨by linarith, by linarith⟩
  by_cases H : balancedScore p a ≤ halfMassScore p a
  · have hq : (1/2:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc]
    refine ⟨1-a,hx,1/2,hq,threeLevels_admissible hx hq,?_⟩
    intro b hb
    rw [halfMass_spread ⟨h0,h1⟩ hp]
    exact (hm hb).trans (max_eq_right H).le
  · have ha0 : 0 < a := lt_of_le_of_ne h0 (by
      intro h; subst a
      apply H
      norm_num [balancedScore, halfMassScore, Real.zero_rpow hp.ne'])
    have ha1 : a < 1/2 := lt_of_le_of_ne h1 (by
      intro h; subst a
      apply H
      unfold balancedScore halfMassScore
      have ht : 0 ≤ (1/2:ℝ)^p := Real.rpow_nonneg (by norm_num) _
      norm_num at * <;> linarith)
    have hd : 0 < 1+a := by linarith
    have hq : a/(1+a) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg h0 hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩
    refine ⟨1-a,hx,a/(1+a),hq,threeLevels_admissible hx hq,?_⟩
    intro b hb
    rw [balancedCandidate_spread ha0 ha1 hp]
    exact (hm hb).trans (max_eq_left (le_of_not_ge H)).le


end
end OMA.S_mo_385193
end

section
open scoped BigOperators

namespace OMA.S_mo_385193

/-- The mass-split identity forces the same second moment about 3/4 for every
admissible law, irrespective of its finite real support. -/
theorem admissible_centered_moment {w : Law} (hw : Admissible w) :
    ∑ x ∈ w.support, w x * (x - 3/4)^2 = 1/16 := by
  classical
  obtain ⟨_, hsupport, hmass, hsplit⟩ := hw
  let f (x : ℝ) := w x * ((x - 3/4)^2 - 1/16)
  let s := w.support ∪ w.support.image (fun x : ℝ => 1-x)
  have sinterval {x : ℝ} (hx : x ∈ s) : x ∈ Set.Icc (0 : ℝ) 1 := by
    rcases Finset.mem_union.mp hx with h | h
    · exact hsupport _ h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨h0, h1⟩ := hsupport _ hy
      constructor <;> linarith
  have reflect {x : ℝ} (hx : x ∈ s) : 1-x ∈ s := by
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, h, rfl⟩)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      simpa only [sub_sub_cancel] using Finset.mem_union_left (w.support.image (fun x : ℝ => 1-x)) hy
  have pair (x : ℝ) (hx : x ∈ Set.Ioc (1/2 : ℝ) 1) : f x + f (1-x) = 0 := by
    obtain ⟨h, k⟩ := hsplit x hx
    dsimp only [f]
    linear_combination ((x - 3/4)^2 - 1/16) * h + (((1-x)-3/4)^2 - 1/16) * k
  have cancel (x : ℝ) (hx : x ∈ s) : f x + f (1-x) = 0 := by
    obtain ⟨h0, h1⟩ := sinterval hx
    rcases lt_trichotomy x (1/2 : ℝ) with h | rfl | h
    · have h' := pair (1-x) ⟨by linarith, by linarith⟩
      rw [sub_sub_cancel] at h'
      linarith
    · norm_num [f]
    · exact pair x ⟨h, h1⟩
  have simage : s.image (fun x : ℝ => 1-x) = s := by
    ext x
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      exact reflect hy
    · intro h
      exact Finset.mem_image.mpr ⟨1-x, reflect h, sub_sub_cancel _ _⟩
  have reindex : (∑ x ∈ s, f (1-x)) = ∑ x ∈ s, f x := by
    calc
      (∑ x ∈ s, f (1-x)) = ∑ x ∈ s.image (fun y : ℝ => 1-y), f x := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        dsimp at hab
        linarith
      _ = _ := by rw [simage]
  have vanish : (∑ x ∈ s, f x) + ∑ x ∈ s, f (1-x) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero cancel
  rw [reindex] at vanish
  have pad : (∑ x ∈ w.support, f x) = ∑ x ∈ s, f x := by
    apply Finset.sum_subset (Finset.subset_union_left)
    intro x _ hx
    have h : w x = 0 := by
      by_contra hn
      exact hx (Finsupp.mem_support_iff.mpr hn)
    simp [f, h]
  have small : (∑ x ∈ w.support, f x) = 0 := by linarith
  simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass] at small
  linarith


end OMA.S_mo_385193
end

section
namespace OMA.S_mo_385193
open scoped BigOperators
open Finset

private noncomputable def prev (s : Finset ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ t ∈ s.filter (· < x), w t

private lemma telescope (s : Finset ℝ) (w F : ℝ → ℝ) :
    ∑ x ∈ s, (F (prev s w x + w x) - F (prev s w x)) =
      F (∑ x ∈ s, w x) - F 0 := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | @insert a s ha ih =>
    have hn : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hprev (x : ℝ) (hx : x ∈ s) : prev (insert a s) w x = prev s w x := by
      simp [prev, Finset.filter_insert, not_lt_of_ge (ha x hx).le]
    have hlast : prev (insert a s) w a = ∑ x ∈ s, w x := by
      simp [prev, Finset.filter_insert, Finset.filter_true_of_mem ha]
    rw [Finset.sum_insert hn, Finset.sum_insert hn, hlast]
    have hs : (∑ x ∈ s, (F (prev (insert a s) w x + w x) - F (prev (insert a s) w x))) =
        ∑ x ∈ s, (F (prev s w x + w x) - F (prev s w x)) :=
      Finset.sum_congr rfl (fun x hx => by rw [hprev x hx])
    rw [hs, ih]
    rw [add_comm (w a)]; ring

private lemma bounds {w : Law} (hw : Admissible w) {y : ℝ} (hy : y ∈ w.support) :
    0 ≤ below w y ∧ below w y + w y ≤ 1 := by
  classical
  refine ⟨Finset.sum_nonneg (fun x _ => hw.1 x), ?_⟩
  have hn : y ∉ w.support.filter (· < y) := by simp
  have hs : insert y (w.support.filter (· < y)) ⊆ w.support :=
    Finset.insert_subset hy (Finset.filter_subset ..)
  have h := Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hw.1 i)
  rw [Finset.sum_insert hn, hw.2.2.1] at h
  unfold below
  linarith

theorem overlap_col {w : Law} (hw : Admissible w) {y : ℝ} (hy : y ∈ w.support) :
    ∑ x ∈ w.support, overlap w x y = w y := by
  classical
  let l := 1 - (below w y + w y)
  let u := 1 - below w y
  let F := fun t : ℝ => max l (min u t)
  obtain ⟨hb, he⟩ := bounds hw hy
  have hwy := hw.1 y
  have hl : 0 ≤ l := by dsimp [l]; linarith
  have hu : u ≤ 1 := by dsimp [u]; linarith
  have hlu : l ≤ u := by dsimp [l,u]; linarith
  have hu0 := hl.trans hlu
  have hlocal (x : ℝ) : overlap w x y =
      F (prev w.support w x + w x) - F (prev w.support w x) := by
    have hx := hw.1 x
    change max 0 (min (below w x + w x) u - max (below w x) l) =
      max l (min u (below w x + w x)) - max l (min u (below w x))
    simp only [max_def, min_def]
    split_ifs <;> linarith
  simp_rw [hlocal]
  rw [telescope, hw.2.2.1]
  simp only [F, min_eq_left hu, max_eq_right hlu, min_eq_right hu0, max_eq_left hl]
  dsimp [u,l]
  ring

theorem overlap_symm (w : Law) (x y : ℝ) : overlap w x y = overlap w y x := by
  unfold overlap
  congr 1
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem overlap_row {w : Law} (hw : Admissible w) {x : ℝ} (hx : x ∈ w.support) :
    ∑ y ∈ w.support, overlap w x y = w x := by
  calc
    _ = ∑ y ∈ w.support, overlap w y x := Finset.sum_congr rfl (fun y _ => overlap_symm w x y)
    _ = _ := overlap_col hw hx

end OMA.S_mo_385193
end

section
open scoped BigOperators

namespace OMA.S_mo_385193

theorem spread_two_le {w : Law} (hw : Admissible w) : spread 2 w ≤ 1/4 := by
  classical
  let m (x : ℝ) := (x - 3/4)^2
  have hm : (∑ x ∈ w.support, w x * m x) = 1/16 := admissible_centered_moment hw
  have row (x : ℝ) (hx : x ∈ w.support) :
      (∑ y ∈ w.support, overlap w x y * m x) = w x * m x := by
    rw [← Finset.sum_mul, overlap_row hw hx]
  have col (y : ℝ) (hy : y ∈ w.support) :
      (∑ x ∈ w.support, overlap w x y * m y) = w y * m y := by
    rw [← Finset.sum_mul, overlap_col hw hy]
  have colsum : (∑ x ∈ w.support, ∑ y ∈ w.support, overlap w x y * m y) = 1/16 := by
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl col).trans hm
  have rowsum : (∑ x ∈ w.support, ∑ y ∈ w.support, overlap w x y * m x) = 1/16 :=
    (Finset.sum_congr rfl row).trans hm
  have point (x y : ℝ) : |x-y|^(2:ℝ) ≤ 2 * (m x + m y) := by
    rw [Real.rpow_two, sq_abs]
    dsimp only [m]
    nlinarith [sq_nonneg (x+y-3/2)]
  calc
    spread 2 w ≤ ∑ x ∈ w.support, ∑ y ∈ w.support,
        2 * (overlap w x y * m x + overlap w x y * m y) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      calc
        _ ≤ overlap w x y * (2*(m x + m y)) :=
          mul_le_mul_of_nonneg_left (point x y) (le_max_left _ _)
        _ = _ := by ring
    _ = 1/4 := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, rowsum, colsum]
      norm_num



/-- Jensen applied to the coupling gives a sharp upper bound for 0 < p ≤ 2. -/
theorem spread_le_half_rpow {w : Law} (hw : Admissible w) {p : ℝ}
    (hp : 0 < p) (hp2 : p ≤ 2) : spread p w ≤ (1/2 : ℝ)^p := by
  classical
  let s := w.support ×ˢ w.support
  let k := fun z : ℝ × ℝ => overlap w z.1 z.2
  let d := fun z : ℝ × ℝ => |z.1-z.2|^(2:ℝ)
  have kn (z : ℝ × ℝ) (_ : z ∈ s) : 0 ≤ k z := le_max_left _ _
  have kt : (∑ z ∈ s, k z) = 1 := by
    dsimp only [s,k]
    rw [Finset.sum_product]
    exact (Finset.sum_congr rfl (fun x hx => overlap_row hw hx)).trans hw.2.2.1
  have dn (z : ℝ × ℝ) (_ : z ∈ s) : d z ∈ Set.Ici (0:ℝ) :=
    Real.rpow_nonneg (abs_nonneg _) _
  have conc := Real.concaveOn_rpow (p := p/2) (by linarith) (by linarith)
  have h := conc.le_map_sum kn kt dn
  have pw (x y : ℝ) : (|x-y|^(2:ℝ))^(p/2) = |x-y|^p := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  have jensen : spread p w ≤ (spread 2 w)^(p/2) := by
    simpa only [smul_eq_mul,s,k,d,Finset.sum_product,pw,spread] using h
  have hn : 0 ≤ spread 2 w := by
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro y _
    exact mul_nonneg (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)
  calc
    _ ≤ (spread 2 w)^(p/2) := jensen
    _ ≤ (1/4:ℝ)^(p/2) := Real.rpow_le_rpow hn (spread_two_le hw) (by linarith)
    _ = (1/2:ℝ)^p := by
      rw [show (1/4:ℝ) = (1/2:ℝ)^(2:ℝ) by rw [Real.rpow_two]; norm_num,
        ← Real.rpow_mul (by norm_num : 0 ≤ (1/2:ℝ))]
      congr 1
      ring

end OMA.S_mo_385193
end

section
open scoped BigOperators
namespace OMA.S_mo_385193

theorem paired_expectation_le {w : Law} (hw : Admissible w) (h : ℝ → ℝ) (c : ℝ)
    (hc : ∀ x ∈ Set.Icc (1/2 : ℝ) 1, x * h x + (1-x) * h (1-x) ≤ c) :
    ∑ x ∈ w.support, w x * h x ≤ c := by
  classical
  obtain ⟨hn, hsupport, hmass, hsplit⟩ := hw
  let f (x : ℝ) := w x * (h x - c)
  let s := w.support ∪ w.support.image (fun x : ℝ => 1-x)
  have sinterval {x : ℝ} (hx : x ∈ s) : x ∈ Set.Icc (0 : ℝ) 1 := by
    rcases Finset.mem_union.mp hx with h | h
    · exact hsupport _ h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨h0, h1⟩ := hsupport _ hy
      constructor <;> linarith
  have reflect {x : ℝ} (hx : x ∈ s) : 1-x ∈ s := by
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, h, rfl⟩)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      simpa only [sub_sub_cancel] using Finset.mem_union_left (w.support.image (fun x : ℝ => 1-x)) hy
  have pair (x : ℝ) (hx : x ∈ Set.Ioc (1/2 : ℝ) 1) : f x + f (1-x) ≤ 0 := by
    obtain ⟨h1, h2⟩ := hsplit x hx
    have hb := mul_nonpos_of_nonneg_of_nonpos (add_nonneg (hn x) (hn (1-x)))
      (sub_nonpos.mpr (hc x ⟨hx.1.le, hx.2⟩))
    calc
      f x + f (1-x) = (w x + w (1-x)) * (x * h x + (1-x) * h (1-x) - c) := by
        dsimp [f]
        linear_combination (h x - c) * h1 + (h (1-x) - c) * h2
      _ ≤ 0 := hb
  have cancel (x : ℝ) (hx : x ∈ s) : f x + f (1-x) ≤ 0 := by
    obtain ⟨h0, h1⟩ := sinterval hx
    rcases lt_trichotomy x (1/2 : ℝ) with hl | rfl | hg
    · have h' := pair (1-x) ⟨by linarith, by linarith⟩
      rw [sub_sub_cancel] at h'
      linarith
    · have hh := hc (1/2) ⟨by norm_num, by norm_num⟩
      norm_num at hh ⊢
      have hhalf : h (1 / 2) ≤ c := by linarith
      dsimp [f]
      norm_num
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (hn (1/2)) (sub_nonpos.mpr hhalf)]
    · exact pair x ⟨hg, h1⟩
  have simage : s.image (fun x : ℝ => 1-x) = s := by
    ext x
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      exact reflect hy
    · intro h
      exact Finset.mem_image.mpr ⟨1-x, reflect h, sub_sub_cancel _ _⟩
  have reindex : (∑ x ∈ s, f (1-x)) = ∑ x ∈ s, f x := by
    calc
      (∑ x ∈ s, f (1-x)) = ∑ x ∈ s.image (fun y : ℝ => 1-y), f x := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        dsimp at hab
        linarith
      _ = _ := by rw [simage]
  have vanish : (∑ x ∈ s, f x) + ∑ x ∈ s, f (1-x) ≤ 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonpos cancel
  rw [reindex] at vanish
  have pad : (∑ x ∈ w.support, f x) = ∑ x ∈ s, f x := by
    apply Finset.sum_subset (Finset.subset_union_left)
    intro x _ hx
    have h : w x = 0 := by
      by_contra hn
      exact hx (Finsupp.mem_support_iff.mpr hn)
    simp [f, h]
  have small : (∑ x ∈ w.support, f x) ≤ 0 := by linarith
  simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul] at small
  linarith

/-- A pointwise cost majorant and its per-complementary-pair budget suffice
    to bound the original finite rearrangement functional. -/
theorem dual_bound {w : Law} (hw : Admissible w) (p K : ℝ) (h : ℝ → ℝ)
    (hcost : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |x-y| ^ p ≤ h x + h y)
    (hbudget : ∀ x ∈ Set.Icc (1/2 : ℝ) 1, x * h x + (1-x) * h (1-x) ≤ K/2) :
    spread p w ≤ K := by
  classical
  have bound := paired_expectation_le hw h (K/2) hbudget
  have rows : (∑ x ∈ w.support, ∑ y ∈ w.support, overlap w x y * h x) =
      ∑ x ∈ w.support, w x * h x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.sum_mul, overlap_row hw hx]
  have cols : (∑ x ∈ w.support, ∑ y ∈ w.support, overlap w x y * h y) =
      ∑ y ∈ w.support, w y * h y := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    rw [← Finset.sum_mul, overlap_col hw hy]
  calc
    spread p w ≤ ∑ x ∈ w.support, ∑ y ∈ w.support, overlap w x y * (h x + h y) := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      exact mul_le_mul_of_nonneg_left (hcost x (hw.2.1 _ hx) y (hw.2.1 _ hy)) (le_max_left _ _)
    _ = (∑ x ∈ w.support, w x * h x) + ∑ x ∈ w.support, w x * h x := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [rows, cols]
    _ ≤ K := by linarith

end OMA.S_mo_385193
end

section
namespace OMA.S_mo_385193
noncomputable section

def scalarLow (p m k a : ℝ) : ℝ :=
  max ((1-a)^p-m) ((1-a-k)^p)

def scalarB (p m k a : ℝ) : ℝ :=
  a / (1-a) * (scalarLow p m k a - m)

def scalarHigh (p m k a : ℝ) : ℝ := m - scalarB p m k a

theorem scalarB_eq_branches {p m k a : ℝ} (ha : a ∈ Set.Icc 0 (1/2 : ℝ)) :
    scalarB p m k a = max (a/(1-a)*((1-a)^p - 2*m))
      (a/(1-a)*((1-a-k)^p-m)) := by
  have hr : 0 ≤ a/(1-a) := div_nonneg ha.1 (by linarith [ha.2])
  unfold scalarB scalarLow
  rw [← max_sub_sub_right, mul_max_of_nonneg _ _ hr]
  ring_nf

private def potential (L H : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 1/2 ∨ (x = 1/2 ∧ L x ≤ H (1-x)) then L x else H (1-x)

private theorem potential_low {L H : ℝ → ℝ} {x : ℝ} (hx : x ≤ 1/2) :
    potential L H x ≤ L x := by
  unfold potential
  split_ifs with h
  · rfl
  · have he : x = 1/2 := hx.eq_of_not_lt (fun hlt => h (Or.inl hlt))
    by_contra! hn
    exact h (Or.inr ⟨he, hn.le⟩)

private theorem potential_high {L H : ℝ → ℝ} {x : ℝ} (hx : 1/2 ≤ x) :
    potential L H x ≤ H (1-x) := by
  unfold potential
  split_ifs with h
  · rcases h with h | h
    · linarith
    · exact h.2
  · rfl

private theorem potential_cases (L H : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ∃ a ∈ Set.Icc (0 : ℝ) (1/2),
      (x = a ∧ potential L H x = L a) ∨
      (x = 1-a ∧ potential L H x = H a) := by
  unfold potential
  split_ifs with e
  · exact ⟨x, ⟨hx.1, e.elim (·.le) (fun he => he.1.le)⟩, Or.inl ⟨rfl,rfl⟩⟩
  · have h : 1/2 ≤ x := le_of_not_gt (fun t => e (Or.inl t))
    exact ⟨1-x, ⟨by linarith [hx.2], by linarith⟩, Or.inr ⟨by ring, rfl⟩⟩

private theorem scalar_pair_budget {p m k : ℝ} {x : ℝ} (hx : x ∈ Set.Icc (1/2 : ℝ) 1) :
    let h := potential (scalarLow p m k) (scalarHigh p m k)
    x*h x + (1-x)*h (1-x) ≤ m := by
  dsimp only
  have h₁ := @potential_high (scalarLow p m k) (scalarHigh p m k) x hx.1
  have h₂ := @potential_low (scalarLow p m k) (scalarHigh p m k) (1-x) (by linarith [hx.1])
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (by linarith [hx.1]))
    (mul_le_mul_of_nonneg_left h₂ (by linarith [hx.2])))
  unfold scalarHigh scalarB
  rw [sub_sub_cancel]
  have hpos : x ≠ 0 := by linarith [hx.1]
  apply le_of_eq
  field_simp
  ring

private theorem scalar_low_low {p m k : ℝ} (hp : 0 ≤ p) (hk : k ≤ 1/2)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 (1/2 : ℝ)) (hb : b ∈ Set.Icc 0 (1/2 : ℝ)) :
    |a-b|^p ≤ scalarLow p m k a + scalarLow p m k b := by
  have hn (z : ℝ) (hz : z ≤ 1/2) : 0 ≤ scalarLow p m k z :=
    le_trans (Real.rpow_nonneg (by linarith : 0 ≤ 1-z-k) _) (le_max_right _ _)
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (by linarith : a-b ≤ 0)]
    have h := Real.rpow_le_rpow (by linarith : 0 ≤ -(a-b))
      (by linarith [hb.2] : -(a-b) ≤ 1-a-k) hp
    exact h.trans ((le_max_right _ _).trans (le_add_of_nonneg_right (hn b hb.2)))
  · rw [abs_of_nonneg (by linarith : 0 ≤ a-b)]
    have h := Real.rpow_le_rpow (by linarith : 0 ≤ a-b)
      (by linarith [ha.2] : a-b ≤ 1-b-k) hp
    exact h.trans ((le_max_right _ _).trans (le_add_of_nonneg_left (hn a ha.2)))

private theorem scalar_cost {p m k : ℝ} (hp : 0 ≤ p) (hk : k ≤ 1/2)
    (hmix : ∀ a ∈ Set.Icc 0 (1/2 : ℝ), ∀ b ∈ Set.Icc 0 (1/2 : ℝ),
      (1-a-b)^p + scalarB p m k b ≤ scalarLow p m k a + m)
    (hhh : ∀ a ∈ Set.Icc 0 (1/2 : ℝ), ∀ b ∈ Set.Icc 0 (1/2 : ℝ),
      |a-b|^p + scalarB p m k a + scalarB p m k b ≤ 2*m)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    let h := potential (scalarLow p m k) (scalarHigh p m k)
    |x-y|^p ≤ h x + h y := by
  dsimp only
  obtain ⟨a,ha,h₁⟩ := potential_cases (scalarLow p m k) (scalarHigh p m k) hx
  obtain ⟨b,hb,h₂⟩ := potential_cases (scalarLow p m k) (scalarHigh p m k) hy
  rcases h₁ with ⟨ex,e⟩ | ⟨ex,e⟩ <;> rcases h₂ with ⟨ey,d⟩ | ⟨ey,d⟩ <;> rw [e,d,ex,ey]
  · exact scalar_low_low hp hk ha hb
  · rw [abs_of_nonpos (by linarith [ha.2,hb.2] : a-(1-b) ≤ 0),
      show -(a-(1-b)) = 1-a-b by ring]
    unfold scalarHigh
    linarith [hmix a ha b hb]
  · rw [abs_of_nonneg (by linarith [ha.2,hb.2] : 0 ≤ 1-a-b),
      show 1-a-b = 1-b-a by ring]
    unfold scalarHigh
    linarith [hmix b hb a ha]
  · rw [show 1-a-(1-b) = b-a by ring, abs_sub_comm b a]
    unfold scalarHigh
    linarith [hhh a ha b hb]

/-- Convexity of the real power cost reduces mixed edges to the two endpoints
    0 and k of the linear part of the envelope. -/
theorem scalar_mixed_of_envelope {p m k : ℝ} (hp : 1 ≤ p) (hk : 0 < k) (hk' : k ≤ 1/2)
    (hkm : (1-2*m)*k = m)
    (henv : ∀ b ∈ Set.Icc 0 (1/2 : ℝ),
      scalarB p m k b ≤ (1-2*m)*b ∧ scalarB p m k b ≤ m)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 (1/2 : ℝ)) (hb : b ∈ Set.Icc 0 (1/2 : ℝ)) :
    (1-a-b)^p + scalarB p m k b ≤ scalarLow p m k a + m := by
  let L := scalarLow p m k a
  have h₀ : (1-a)^p ≤ L+m := by
    dsimp only [L, scalarLow]
    linarith [le_max_left ((1-a)^p-m) ((1-a-k)^p)]
  have h₁ : (1-a-k)^p ≤ L := le_max_right _ _
  rcases le_or_gt b k with hbk | hbk
  · let t := b/k
    have ht : 0 ≤ t := div_nonneg hb.1 hk.le
    have ht' : t ≤ 1 := (div_le_one hk).mpr hbk
    have htk : t*k=b := div_mul_cancel₀ _ hk.ne'
    have hc := (convexOn_rpow hp).2
      (show 1-a ∈ Set.Ici (0 : ℝ) from by simp only [Set.mem_Ici]; linarith [ha.2])
      (show 1-a-k ∈ Set.Ici (0 : ℝ) from by simp only [Set.mem_Ici]; linarith [ha.2])
      (show 0 ≤ 1-t by linarith) ht (show 1-t+t=1 by ring)
    simp only [smul_eq_mul] at hc
    have harg : (1-t)*(1-a)+t*(1-a-k)=1-a-b := by linarith only [htk]
    rw [harg] at hc
    have he := (henv b hb).1
    have hm : (1-2*m)*b=t*m := calc
      _ = (1-2*m)*(t*k) := by rw [htk]
      _ = t*((1-2*m)*k) := by ring
      _ = _ := by rw [hkm]
    rw [hm] at he
    calc
      _ ≤ ((1-t)*(1-a)^p+t*(1-a-k)^p)+t*m := add_le_add hc he
      _ ≤ ((1-t)*(L+m)+t*L)+t*m := by
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht'))
          (mul_le_mul_of_nonneg_left h₁ ht)) (le_refl (t*m))
      _ = _ := by dsimp only [L]; ring
  · have hz : 0 ≤ 1-a-b := by linarith [ha.2,hb.2]
    have h := Real.rpow_le_rpow hz (by linarith : 1-a-b ≤ 1-a-k) (by linarith : 0 ≤ p)
    exact add_le_add (h.trans h₁) (henv b hb).2

/-- Scalar envelope and high/high estimates certify the spread of every
    admissible finite law, for the explicit potentials in the certificate. -/
theorem spread_le_of_scalar_certificate {w : Law} (hw : Admissible w)
    {p m k : ℝ} (hp : 1 ≤ p) (hk : 0 < k) (hk' : k ≤ 1/2)
    (hkm : (1-2*m)*k = m)
    (henv : ∀ b ∈ Set.Icc 0 (1/2 : ℝ),
      scalarB p m k b ≤ (1-2*m)*b ∧ scalarB p m k b ≤ m)
    (hhh : ∀ a ∈ Set.Icc 0 (1/2 : ℝ), ∀ b ∈ Set.Icc 0 (1/2 : ℝ),
      |a-b|^p + scalarB p m k a + scalarB p m k b ≤ 2*m) :
    spread p w ≤ 2*m := by
  apply dual_bound hw p (2*m) (potential (scalarLow p m k) (scalarHigh p m k))
  · intro x hx y hy
    exact scalar_cost (by linarith) hk'
      (fun a ha b hb => scalar_mixed_of_envelope hp hk hk' hkm henv ha hb) hhh hx hy
  · intro x hx
    rw [show (2*m)/2 = m by ring]
    exact scalar_pair_budget (p := p) (m := m) (k := k) hx


end
end OMA.S_mo_385193
end

section
/-! Real inequalities used by the three accepting cases of the interval checker. -/
namespace OMA.S_mo_385193.HighHigh

/-- Turn a lower estimate on the magnitude of the derivative into the local
quadratic deficit at its stationary point. -/
theorem deficit_of_derivative {f g : ℝ → ℝ} {c u z : ℝ}
    (hf : ∀ t ∈ Set.uIcc u z, HasDerivAt f ((u-t) * g t) t)
    (hg : ∀ t ∈ Set.uIcc u z, c ≤ g t) :
    c / 2 * (z-u)^2 ≤ f u - f z := by
  let F (t : ℝ) := f t + c / 2 * (t-u)^2
  have hd (t : ℝ) (ht : t ∈ Set.uIcc u z) :
      HasDerivAt F ((u-t) * (g t-c)) t := by
    dsimp [F]
    convert (hf t ht).add ((((hasDerivAt_id t).sub_const u).pow 2).const_mul (c/2)) using 1 <;> first | rfl | (norm_num [id_eq]; ring)
  have hc : ContinuousOn F (Set.uIcc u z) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  rcases lt_trichotomy z u with h | rfl | h
  · rw [Set.uIcc_of_ge h.le] at hc
    obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope F (fun s => (u-s)*(g s-c))
      h hc (fun s hs => hd s (by rw [Set.uIcc_of_ge h.le]; exact Set.Ioo_subset_Icc_self hs))
    have ht' : t ∈ Set.uIcc u z := by rw [Set.uIcc_of_ge h.le]; exact Set.Ioo_subset_Icc_self ht
    have hder := mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr (hg t ht'))
    have hF := mul_nonneg hder (sub_nonneg.mpr h.le)
    rw [(eq_div_iff (sub_ne_zero.mpr h.ne')).mp heq] at hF
    simp [F] at hF
    linarith
  · simp
  · rw [Set.uIcc_of_le h.le] at hc
    obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope F (fun s => (u-s)*(g s-c))
      h hc (fun s hs => hd s (by rw [Set.uIcc_of_le h.le]; exact Set.Ioo_subset_Icc_self hs))
    have ht' : t ∈ Set.uIcc u z := by rw [Set.uIcc_of_le h.le]; exact Set.Ioo_subset_Icc_self ht
    have hder := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.1.le) (sub_nonneg.mpr (hg t ht'))
    have hF := mul_nonpos_of_nonpos_of_nonneg hder (sub_nonneg.mpr h.le)
    rw [(eq_div_iff (sub_ne_zero.mpr h.ne')).mp heq] at hF
    simp [F] at hF
    linarith

/-- The first-position envelope suffices if the tangent slope of the power
already dominates the linear part at the nearest separation. -/
theorem endpoint_leaf {a b p m Bₐ B₀ B₁ : ℝ} (hp : 1 ≤ p)
    (ha : 0 ≤ a) (hab : a < b) (hlin : Bₐ ≤ (1-2*m)*a)
    (hslope : 1-2*m ≤ p*(b-a)^(p-1))
    (h₀ : b^p + B₀ ≤ 2*m) (h₁ : b^p + B₁ ≤ 2*m) :
    (b-a)^p + Bₐ + max B₀ B₁ ≤ 2*m := by
  have hp' : 0 ≤ p-1 := by linarith
  have ht : (1-2*m)*a ≤ b^p-(b-a)^p := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp
    · have h : b-a < b := by linarith
      obtain ⟨s, hs, hr⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => s^p)
        (fun s => p*s^(p-1)) h (Real.continuous_rpow_const (by linarith : 0 ≤ p)).continuousOn
        (fun _ _ => Real.hasDerivAt_rpow_const (Or.inr hp))
      have hps := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hab.le) hs.1.le hp') (show 0≤p by linarith)
      have hmul := mul_le_mul_of_nonneg_right (hslope.trans hps) ha
      have eq := (eq_div_iff (show b-(b-a) ≠ 0 by linarith)).mp hr
      nlinarith
  rcases le_total B₀ B₁ with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

/-- Combine two local deficits across one box. -/
theorem quadratic_leaf {a b p K m u Bₐ Bᵦ : ℝ} (hp : 2 ≤ p) (hab : a ≤ b)
    (hk : 2*(b-a)^(p-2) ≤ K)
    (hₐ : K*(a-u)^2 ≤ m-Bₐ) (hᵦ : K*(b-u)^2 ≤ m-Bᵦ) :
    (b-a)^p + Bₐ + Bᵦ ≤ 2*m := by
  have hr : 0 ≤ (b-a)^(p-2) := Real.rpow_nonneg (sub_nonneg.mpr hab) _
  have hsplit : (b-a)^p = (b-a)^(p-2) * (b-a)^2 := by
    calc
      (b-a)^p = (b-a)^((p-2)+2) := by congr 1; ring
      _ = (b-a)^(p-2) * (b-a)^(2 : ℝ) := Real.rpow_add_of_nonneg (sub_nonneg.mpr hab) (by linarith) (by norm_num)
      _ = _ := by norm_cast
  have hs : (b-a)^2 ≤ 2*((a-u)^2+(b-u)^2) := by nlinarith [sq_nonneg (a+b-2*u)]
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hs hr, mul_le_mul_of_nonneg_right hk
    (add_nonneg (sq_nonneg (a-u)) (sq_nonneg (b-u)))]

end OMA.S_mo_385193.HighHigh
end

section
namespace OMA.S_mo_385193

/-- Sharp maximum of b (L-b)^p on [0,L], at L/(p+1). -/
theorem shifted_power_peak {p L b : ℝ} (hp : 1 ≤ p) (hL : 0 ≤ L)
    (hb0 : 0 ≤ b) (hbL : b ≤ L) :
    b*(L-b)^p ≤ L^(p+1)*(p/(p+1))^p/(p+1) := by
  let u := L/(p+1)
  have hden : 0 < p+1 := by linarith
  have hu : u * (p+1) = L := div_mul_cancel₀ _ hden.ne'
  have hu0 : 0 ≤ u := div_nonneg hL hden.le
  have huL : u ≤ L := by nlinarith [mul_nonneg hu0 (show 0 ≤ p by linarith)]
  have segment {t : ℝ} (ht : t ∈ Set.uIcc u b) : 0 ≤ L-t :=
    sub_nonneg.mpr ((Set.uIcc_subset_Icc (show u ∈ Set.Icc 0 L from ⟨hu0,huL⟩)
      (show b ∈ Set.Icc 0 L from ⟨hb0,hbL⟩)) ht).2
  let f (x : ℝ) := x*(L-x)^p
  let g (x : ℝ) := (p+1)*(L-x)^(p-1)
  have hder (x : ℝ) (hx : x ∈ Set.uIcc u b) : HasDerivAt f ((u-x)*g x) x := by
    have Id : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have sub : HasDerivAt (fun t : ℝ => L-t) (0-1) x := (hasDerivAt_const x L).sub Id
    have deriv := Id.mul (sub.rpow_const (p := p) (Or.inr hp))
    have he : (L-x)^p = (L-x)^(p-1)*(L-x) := by
      convert Real.rpow_add_one' (segment hx) (y := p-1) (by linarith) using 1 <;> ring_nf
    have calc_deriv : (u-x)*g x =
        1*(L-x)^p + x*((0-1)*p*(L-x)^(p-1)) := by
      dsimp only [g]
      rw [he]
      linear_combination (L-x)^(p-1)*hu
    rw [calc_deriv]
    exact deriv
  have hh := HighHigh.deficit_of_derivative (c := 0) hder
    (fun t ht => mul_nonneg hden.le (Real.rpow_nonneg (segment ht) (p-1)))
  have hmax : f b ≤ f u := by linarith
  have hfact : L-u=L*(p/(p+1)) := by
    dsimp only [u]
    field_simp
    ring
  calc
    _ = f b := rfl
    _ ≤ f u := hmax
    _ = _ := by
      dsimp only [f]
      rw [hfact, Real.mul_rpow hL (div_nonneg (by linarith) hden.le),
        Real.rpow_add_one' hL hden.ne']
      dsimp only [u]
      ring

/-- The shift k from the scalar envelope shrinks the sharp peak enough
    to fit the score of the explicit witness a=1/(p+1). -/
theorem shifted_power_le_witness {p k b : ℝ} (hp : 2 ≤ p) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hk : 1/(p+1)^2 ≤ k) (hb0 : 0 ≤ b) (hb : b ≤ 1-k) :
    b*(1-b-k)^p ≤ (p/(p+1))^p/(p+2) := by
  have hr : 0 < p+1 := by linarith
  have hr' : 0 < p+2 := by linarith
  have hL : 0 ≤ 1-k := by linarith
  have hbnd := shifted_power_peak (by linarith : 1 ≤ p) hL hb0 hb
  rw [show 1-k-b = 1-b-k by ring] at hbnd
  have hprod : ((1-k)*(1+k))^(p+1) ≤ 1 := Real.rpow_le_one
    (mul_nonneg hL (by linarith)) (by nlinarith [sq_nonneg k]) hr.le
  rw [Real.mul_rpow hL (by linarith : 0 ≤ 1+k)] at hprod
  have hber := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ k)
    (by linarith : 1 ≤ p+1)
  have hbudget := (mul_le_mul_of_nonneg_left hber (Real.rpow_nonneg hL (p+1))).trans hprod
  have hrecip := (div_le_iff₀ (sq_pos_of_pos hr)).mp hk
  have hcoef : p+2 ≤ (p+1)*(1+(p+1)*k) := by nlinarith only [hrecip]
  have hratio : (1-k)^(p+1)*(p+2) ≤ p+1 := by
    nlinarith only [mul_le_mul_of_nonneg_left hcoef (Real.rpow_nonneg hL (p+1)),
      mul_le_mul_of_nonneg_left hbudget hr.le]
  have hnum : 0 ≤ (p/(p+1))^p := Real.rpow_nonneg (div_nonneg (by linarith) hr.le) p
  apply hbnd.trans
  apply (div_le_div_iff₀ hr hr').mpr
  nlinarith only [mul_le_mul_of_nonneg_right hratio hnum]

end OMA.S_mo_385193
end

section
namespace OMA.S_mo_385193

/-- The two upper bounds on the potential used on mixed low/high edges. -/
theorem scalar_envelope {p k m : ℝ}
    (hp : 2 ≤ p) (hm : 0 ≤ m) (hkm : m ≤ k)
    (hk : 1/(p+1)^2 ≤ k) (hk' : k ≤ 1/2)
    (hf : ∀ b ∈ Set.Icc 0 (1/2 : ℝ), b*(1-b)^p/(1+b) ≤ m)
    (hwit : (p/(p+1))^p/(p+2) ≤ m)
    (b : ℝ) (hb : b ∈ Set.Icc 0 (1/2 : ℝ)) :
    scalarB p m k b ≤ (1-2*m)*b ∧ scalarB p m k b ≤ m := by
  obtain ⟨hb0,hb1⟩ := hb
  have hden : 0 < 1-b := by linarith
  have hp' : 1 ≤ p := by linarith
  have hbpow := Real.rpow_le_self_of_le_one hden.le (by linarith : 1-b ≤ 1) hp'
  have hkpow := Real.rpow_le_self_of_le_one (by linarith : 0 ≤ 1-b-k)
    (by linarith : 1-b-k ≤ 1) hp'
  have hbnd := (div_le_iff₀ (by linarith : 0 < 1+b)).mp (hf b ⟨hb0,hb1⟩)
  have hshift := (shifted_power_le_witness hp (hm.trans hkm) (by linarith : k ≤ 1)
    hk hb0 (by linarith : b ≤ 1-k)).trans hwit
  have hbm := mul_nonneg hb0 hm
  have h₀ : (1-b)^p - 2*m ≤ (1-2*m)*(1-b) := by nlinarith only [hbpow,hbm]
  have h₁ : (1-b-k)^p - m ≤ (1-2*m)*(1-b) := by nlinarith only [hkpow,hkm,hbm]
  rw [scalarB_eq_branches ⟨hb0,hb1⟩]
  constructor <;> apply max_le <;> rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  · nlinarith only [mul_le_mul_of_nonneg_left h₀ hb0]
  · nlinarith only [mul_le_mul_of_nonneg_left h₁ hb0]
  · nlinarith only [hbnd]
  · nlinarith only [hshift]

end OMA.S_mo_385193
end

section
namespace OMA.S_mo_385193

theorem mass_lower_witness {p m : ℝ} (hp : 2 ≤ p)
    (hscore : ∀ a ∈ Set.Icc (0 : ℝ) (1/2), a*(1-a)^p/(1+a) ≤ m) :
    (p/(p+1))^p/(p+2) ≤ m := by
  have hp0 : 0 < p := by linarith
  have h1 : 0 < p+1 := by linarith
  have h2 : 0 < p+2 := by linarith
  have hw : 1/(p+1) ∈ Set.Icc (0:ℝ) (1/2) := by
    exact ⟨by positivity, (div_le_iff₀ h1).mpr (by linarith)⟩
  have h := hscore _ hw
  rw [show 1-1/(p+1) = p/(p+1) by field_simp; ring] at h
  have hid' : 1/(p+1) * (p/(p+1))^p / (1+1/(p+1)) = (p/(p+1))^p/(p+2) := by
    field_simp
    ring
  rw [hid'] at h
  exact h

/-- An explicit complementary pair gives a lower bound uniform in p. -/
theorem mass_lower_of_scores {p m : ℝ} (hp : 2 ≤ p)
    (hscore : ∀ a ∈ Set.Icc (0 : ℝ) (1/2), a*(1-a)^p/(1+a) ≤ m) :
    1/(Real.exp 1*(p+2)) ≤ m := by
  have hp0 : 0 < p := by linarith
  have h1 : 0 < p+1 := by linarith
  have h2 : 0 < p+2 := by linarith
  have hg : 0 < p/(p+1) := div_pos hp0 h1
  have hlog := Real.one_sub_inv_le_log_of_pos hg
  have hmul := mul_le_mul_of_nonneg_right hlog hp0.le
  have hid : (1 - (p/(p+1))⁻¹)*p = -1 := by field_simp; ring
  rw [hid] at hmul
  have hpow : (Real.exp 1)⁻¹ ≤ (p/(p+1))^p := by
    rw [← Real.exp_neg, Real.rpow_def_of_pos hg, Real.exp_le_exp]
    exact hmul
  have h := mass_lower_witness hp hscore
  calc
    1/(Real.exp 1*(p+2)) = (Real.exp 1)⁻¹/(p+2) := by simp [div_eq_mul_inv, mul_inv_rev, mul_comm]
    _ ≤ (p/(p+1))^p/(p+2) := div_le_div_of_nonneg_right hpow h2.le
    _ ≤ m := h

/-- The displacement k=m/(1-2m) from the dual certificate is at least
1/(p+1)^2. -/
theorem displacement_lower {p m : ℝ} (hp : 2 ≤ p) (hm : m ≤ 1/8)
    (hscore : ∀ a ∈ Set.Icc (0 : ℝ) (1/2), a*(1-a)^p/(1+a) ≤ m) :
    1/(p+1)^2 ≤ m/(1-2*m) := by
  have lower := mass_lower_of_scores hp hscore
  have hpos : 0 < Real.exp 1*(p+2) := mul_pos (Real.exp_pos _) (by linarith)
  have hmpos : 0 < m := lt_of_lt_of_le (one_div_pos.mpr hpos) lower
  have he : Real.exp 1 ≤ 11/4 := by linarith [Real.exp_one_lt_d9]
  have he' : Real.exp 1*(p+2) ≤ (11/4)*(p+2) :=
    mul_le_mul_of_nonneg_right he (by linarith)
  have hpoly : Real.exp 1*(p+2) ≤ (p+1)^2+2 := by
    nlinarith [sq_nonneg (p-2)]
  have one : 1 ≤ m*(Real.exp 1*(p+2)) := (div_le_iff₀ hpos).mp lower
  have one' := one.trans (mul_le_mul_of_nonneg_left hpoly hmpos.le)
  apply (div_le_div_iff₀ (by positivity : 0 < (p+1)^2) (by linarith : 0 < 1-2*m)).mpr
  linarith only [one']

/-- A real-exponent Bernoulli bound on the shifted peak factor. -/
theorem shift_factor_le {p k : ℝ} (hp : 2 ≤ p) (hk : 0 ≤ k) (hk1 : k < 1) :
    (1-k)^(p+1) ≤ 1/(1+(p+1)*k) := by
  have hbase : 0 < 1-k := by linarith
  have hp' : 1 ≤ p+1 := by linarith
  have hk' : k ≤ k/(1-k) := by
    apply (le_div_iff₀ hbase).mpr
    nlinarith [sq_nonneg k]
  have h := one_add_mul_self_le_rpow_one_add
    (s := k/(1-k)) (by linarith [div_nonneg hk hbase.le]) hp'
  rw [show 1 + k/(1-k) = (1-k)⁻¹ by field_simp; ring,
    Real.inv_rpow hbase.le] at h
  have h' : 1 + (p+1)*k ≤ ((1-k)^(p+1))⁻¹ :=
    by linarith only [h, mul_le_mul_of_nonneg_left hk' (by linarith : 0 ≤ p+1)]
  have ht : 0 < 1+(p+1)*k := by positivity
  have ht' : 0 < (1-k)^(p+1) := Real.rpow_pos_of_pos hbase _
  rw [← one_div, le_div_iff₀ ht'] at h'
  exact (le_div_iff₀ ht).mpr (by linarith only [h'])

theorem large_ratio_le {p m : ℝ} (hp : 17 ≤ p) (hm : m ≤ 1/8)
    (hscore : ∀ a ∈ Set.Icc (0 : ℝ) (1/2), a*(1-a)^p/(1+a) ≤ m) :
    (1+1/(p+1))/(1+(p+1)*(m/(1-2*m))) ≤ 8/9 := by
  have hmlo := mass_lower_of_scores (by linarith : 2 ≤ p) hscore
  have hpos : 0 < Real.exp 1*(p+2) := mul_pos (Real.exp_pos _) (by linarith)
  have hm0 : 0 < m := (one_div_pos.mpr hpos).trans_le hmlo
  have he := (div_le_iff₀ hpos).mp hmlo
  have h3 : 1 ≤ m*(3*(p+2)) := he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by linarith : 0 ≤ p+2)) hm0.le)
  have hd : 0 < 1-2*m := by linarith
  have hk : m ≤ m/(1-2*m) := (le_div_iff₀ hd).mpr (by nlinarith [sq_nonneg m])
  have hmul := mul_le_mul_of_nonneg_left hk (show 0 ≤ p+1 by linarith)
  have hlo : 1/4 ≤ (p+1)*(m/(1-2*m)) := by
    nlinarith [mul_nonneg (show 0 ≤ p-2 by linarith) hm0.le]
  have hdiv : 1/(p+1) ≤ 1/18 := (div_le_iff₀ (by linarith : 0 < p+1)).mpr (by linarith)
  apply (div_le_iff₀ (by linarith : 0 < 1 + (p+1)*(m/(1-2*m)))).mpr
  linarith

end OMA.S_mo_385193
end

section
namespace OMA.S_mo_385193

theorem spread_le_quarter {p : ℝ} (hp : 2 ≤ p) {w : Law} (hw : Admissible w) :
    spread p w ≤ 1/4 := by
  apply le_trans _ (spread_two_le hw)
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.sum_le_sum
  intro y hy
  apply mul_le_mul_of_nonneg_left _ (le_max_left _ _)
  obtain ⟨h₀,h₁⟩ := hw.2.1 x hx
  obtain ⟨h₂,h₃⟩ := hw.2.1 y hy
  exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
    (by norm_num) hp

/-- The only outstanding input is a pointwise inequality on two scalars in [0,1/2].
The mass parameter is bounded using the two explicitly attained scores. -/
theorem main_of_high_high (p : ℝ) (hp : 2 ≤ p)
    (cert : ∀ m : ℝ, 0 < m → m ≤ 1/8 →
      (∀ b ∈ Set.Icc (0:ℝ) (1/2), b*(1-b)^p/(1+b) ≤ m) →
      (∀ b ∈ Set.Icc (0:ℝ) (1/2), halfMassScore p b ≤ 2*m) →
      ∀ a ∈ Set.Icc (0:ℝ) (1/2), ∀ b ∈ Set.Icc (0:ℝ) (1/2),
        |a-b|^p + scalarB p m (m/(1-2*m)) a + scalarB p m (m/(1-2*m)) b ≤ 2*m) :
    ∃ x ∈ Set.Icc (1/2:ℝ) 1, ∃ q ∈ Set.Icc (0:ℝ) 1,
      Admissible (threeLevels x q) ∧
      ∀ w : Law, Admissible w → spread p w ≤ spread p (threeLevels x q) := by
  obtain ⟨x,hx,q,hq,had,hs⟩ := candidateScores_attained (show 0 < p by linarith)
  refine ⟨x,hx,q,hq,had,?_⟩
  let m := spread p (threeLevels x q) / 2
  let k := m/(1-2*m)
  have hm8 : m ≤ 1/8 := by dsimp [m]; linarith [spread_le_quarter hp had]
  have hf (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) (1/2)) : b*(1-b)^p/(1+b) ≤ m := by
    have h := (le_max_left _ _).trans (hs b hb)
    unfold balancedScore at h
    rw [show 2*b*(1-b)^p/(1+b) = 2*(b*(1-b)^p/(1+b)) by ring] at h
    dsimp [m]
    linarith only [h]
  have hQ (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) (1/2)) : halfMassScore p b ≤ 2*m := by
    have h := (le_max_right _ _).trans (hs b hb)
    dsimp only [m]
    linarith only [h]
  have hm : 0 < m := lt_of_lt_of_le (by positivity) (mass_lower_of_scores hp hf)
  have hd : 0 < 1-2*m := by linarith
  have hk : 0 < k := div_pos hm hd
  have hkm : (1-2*m)*k=m := by dsimp [k]; field_simp
  have hmk : m ≤ k := by nlinarith [mul_nonneg hm.le hk.le]
  have hk' : k ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith)
  have hwit : (p/(p+1))^p/(p+2) ≤ m := by
    have hden : 0 < p+1 := by linarith
    have hs' := hf (1/(p+1)) ⟨by positivity, (div_le_iff₀ hden).mpr (by linarith)⟩
    rw [show 1-1/(p+1) = p/(p+1) by field_simp; ring] at hs'
    calc
      _ = 1/(p+1)*(p/(p+1))^p/(1+1/(p+1)) := by field_simp; ring
      _ ≤ m := hs'
  intro w h
  have henv := scalar_envelope hp hm.le hmk (displacement_lower hp hm8 hf) hk' hf hwit
  have bound := spread_le_of_scalar_certificate h (by linarith : 1 ≤ p) hk hk' hkm henv
    (cert m hm hm8 hf hQ)
  dsimp [m] at bound
  linarith

end OMA.S_mo_385193
end

section
namespace DyadicCertificate.ExactBoxes

/-- Decode an integer endpoint stored at the checker's scale. -/
noncomputable def valR (z : ℤ) : ℝ := (z : ℝ)/S
theorem scale_pos : (0:ℤ) < S := by norm_num [S]
private theorem scale_posR : (0:ℝ) < (S:ℤ) := by exact_mod_cast scale_pos
@[simp] theorem valR_zero : valR 0 = 0 := by simp [valR]
@[simp] theorem valR_scale : valR S = 1 := by simp [valR,scale_posR.ne']
@[simp] theorem valR_half : valR H = 1/2 := by norm_num [valR,H,S]
@[simp] theorem valR_add (x y : ℤ) : valR (x+y) = valR x + valR y := by simp [valR,add_div]
@[simp] theorem valR_sub (x y : ℤ) : valR (x-y) = valR x - valR y := by simp [valR,sub_div]
@[simp] theorem valR_twice (x : ℤ) : valR (2*x) = 2*valR x := by simp [two_mul]
@[simp] theorem valR_le {x y : ℤ} : valR x ≤ valR y ↔ x ≤ y := by
  simp [valR,div_le_div_iff_of_pos_right scale_posR]
@[simp] theorem valR_lt {x y : ℤ} : valR x < valR y ↔ x < y := by
  simp [valR,div_lt_div_iff_of_pos_right scale_posR]
@[simp] theorem valR_max (x y : ℤ) : valR (max x y) = max (valR x) (valR y) := by
  cases le_total x y with
  | inl h => rw [max_eq_right h,max_eq_right (valR_le.mpr h)]
  | inr h => rw [max_eq_left h,max_eq_left (valR_le.mpr h)]
theorem floor_mul (a b : ℤ) : valR (mul a b) ≤ valR a * valR b := (mul_bounds a b scale_pos).1
theorem floor_div (a : ℤ) {b : ℤ} (h : 0<b) : valR (div a b) ≤ valR a / valR b :=
  (div_bounds a h scale_pos).1
theorem ceil_div (a : ℤ) {b : ℤ} (h : 0<b) : valR a / valR b ≤ valR (divu a b) :=
  (div_bounds a h scale_pos).2

/-- The sole abstract interface to dyadic exponent evaluation. -/
def PowerSound : Prop := ∀ {x q : ℤ}, 0 ≤ x → 0 ≤ q →
  valR (lo x q) ≤ (valR x)^(valR q) ∧ (valR x)^(valR q) ≤ valR (hi x q)

theorem pow_box_upper (pw : PowerSound) {X P : ℤ} {x p : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ valR X) (hX : valR X ≤ 1)
    (hP : 0 ≤ P) (hp : valR P ≤ p) :
    x^p ≤ valR (hi X P) := by
  have hX' : 0 ≤ X := valR_le.mp (by simpa using hx.trans hx')
  have hP' : 0 ≤ valR P := by simpa using (valR_le (x:=0)).mpr hP
  exact (Real.rpow_le_rpow hx hx' (hP'.trans hp)).trans
    ((Real.rpow_le_rpow_of_exponent_ge' (hx.trans hx') hX hP' hp).trans (pw hX' hP).2)

theorem pow_box_lower (pw : PowerSound) {X Q : ℤ} {x p : ℝ}
    (hX : 0 ≤ X) (hx : valR X ≤ x) (hx' : x ≤ 1)
    (hp : 0 ≤ p) (hQ : p ≤ valR Q) :
    valR (lo X Q) ≤ x^p := by
  have hQ' : 0 ≤ Q := valR_le.mp (by simpa using hp.trans hQ)
  have hX' : 0 ≤ valR X := by simpa using (valR_le (x:=0)).mpr hX
  exact (pw hX hQ').1.trans ((Real.rpow_le_rpow_of_exponent_ge' hX' (hx.trans hx') hp hQ).trans
    (Real.rpow_le_rpow hX' hx hp))

theorem odds_mono {a b : ℝ} (hab : a ≤ b) (h : b<1) :
    a/(1-a) ≤ b/(1-b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

private theorem branch_round {e z : ℤ} (he : e < S) :
    valR e/(1-valR e) * valR z ≤ valR (ceilQuot (e*z) (S-e)) := by
  have h := (scaled_bounds (e*z) (sub_pos.mpr he) scale_pos).2
  unfold valR
  apply le_trans (le_of_eq ?_) h
  push_cast
  field_simp [scale_posR.ne',show (S:ℝ)-(e:ℝ) ≠ 0 by
    have he' : (e:ℝ) < (S:ℝ) := by exact_mod_cast he
    linarith]

private theorem branch_signed {v : Span} {z : ℤ} {a t : ℝ}
    (h₀ : 0 ≤ v.left) (h₁ : v.right < S) (ha : v.Has a) (ht : t ≤ valR z) :
    a/(1-a)*t ≤ valR (ceilQuot ((if 0 ≤ z then v.right else v.left)*z)
      (S-(if 0 ≤ z then v.right else v.left))) := by
  obtain ⟨hl,hr⟩ := ha
  change valR v.left ≤ a at hl
  change a ≤ valR v.right at hr
  have hr₁ : valR v.right < 1 := by simpa using valR_lt.mpr h₁
  have hla : 0 ≤ a := (by simpa using (valR_le (x:=0)).mpr h₀ : 0 ≤ valR v.left).trans hl
  have hmul := mul_le_mul_of_nonneg_left ht
    (div_nonneg hla (by linarith : 0≤1-a))
  split_ifs with hz
  · exact hmul.trans ((mul_le_mul_of_nonneg_right (odds_mono hr hr₁)
      (by simpa using (valR_le (x:=0)).mpr hz)).trans (branch_round h₁))
  · have hl₁ : v.left < S := lt_of_le_of_lt (valR_le.mp (hl.trans hr)) h₁
    exact hmul.trans ((mul_le_mul_of_nonpos_right (odds_mono hl (hr.trans_lt hr₁))
      (by simpa using (valR_le (y:=0)).mpr (le_of_not_ge hz))).trans (branch_round hl₁))

/-- Bounds on both branches returned by the integer classifier, including
    its choice of the left endpoint when a bracket is negative. -/
theorem branchBounds_sound (pw : PowerSound) {v : Span} {t : Params}
    {P : ℤ} {a p m k : ℝ} (hP : 0 ≤ P) (hp : valR P ≤ p)
    (h₀ : 0 ≤ v.left) (h₁ : v.right ≤ H) (ha : v.Has a)
    (hm : valR t.m ≤ m) (hk : valR t.k ≤ k) (htk : 0 ≤ t.k) (hkh : k ≤ 1/2) :
    a/(1-a)*((1-a)^p-2*m) ≤ valR (branchBounds P t v).1 ∧
    a/(1-a)*((1-a-k)^p-m) ≤ valR (branchBounds P t v).2 := by
  have vh : valR v.right ≤ 1/2 := by simpa using valR_le.mpr h₁
  have vl : 0 ≤ valR v.left := by simpa using (valR_le (x:=0)).mpr h₀
  have vk : 0 ≤ valR t.k := by simpa using (valR_le (x:=0)).mpr htk
  obtain ⟨ha₀,ha₁⟩ := ha
  change valR v.left ≤ a at ha₀
  change a ≤ valR v.right at ha₁
  have vr : v.right < S := valR_lt.mp (by rw [valR_scale]; linarith)
  constructor
  · apply branch_signed h₀ vr ⟨ha₀,ha₁⟩
    rw [valR_sub,valR_twice]
    have h := pow_box_upper (X:=S-v.left) pw (p:=p) (x:=1-a)
      (by linarith) (by simp; linarith) (by simp; linarith) hP hp
    linarith
  · apply branch_signed h₀ vr ⟨ha₀,ha₁⟩
    rw [valR_sub]
    have h := pow_box_upper (X:=S-v.left-t.k) pw (p:=p) (x:=1-a-k)
      (by linarith) (by simp; linarith) (by simp; linarith) hP hp
    linarith

end DyadicCertificate.ExactBoxes
end

section
namespace OMA.S_mo_385193.HighHigh

/-- Soundness of the real inequalities tested at an endpoint leaf.  The bounds
on the second branch and on the mass may be rounded outwards. -/
theorem endpoint_box {P Q C D E p a b m k mlo b₁hi : ℝ}
    (hP : 2 ≤ P) (hPp : P ≤ p) (hpQ : p ≤ Q)
    (ha : a ∈ Set.Icc (0:ℝ) (1/2)) (hb : b ∈ Set.Icc (0:ℝ) (1/2))
    (hac : a ≤ C) (hdb : D ≤ b) (hbe : b ≤ E)
    (hgap : C < D) (hmlo : mlo ≤ m)
    (hlin : scalarB p m k a ≤ (1-2*m)*a)
    (hscore : halfMassScore p b ≤ 2*m)
    (hbranch : b/(1-b)*((1-b-k)^p-m) ≤ b₁hi)
    (htest₁ : 1-2*mlo ≤ P*(D-C)^(Q-1))
    (htest₂ : E^P+b₁hi ≤ 2*mlo) :
    |a-b|^p + scalarB p m k a + scalarB p m k b ≤ 2*m := by
  have hab : a < b := hac.trans_lt (hgap.trans_le hdb)
  have hp : 1 ≤ p := by linarith
  have hd : 0 < D-C := sub_pos.mpr hgap
  have hd' : D-C ≤ b-a := by linarith
  have hd1 : D-C ≤ 1 := by linarith [hb.2,ha.1]
  have hPow : (D-C)^(Q-1) ≤ (b-a)^(p-1) :=
    (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith : p-1 ≤ Q-1)).trans
      (Real.rpow_le_rpow hd.le hd' (by linarith))
  have hslope : 1-2*m ≤ p*(b-a)^(p-1) := by
    have hprod := mul_le_mul hPp hPow (Real.rpow_nonneg hd.le (Q-1)) (by linarith : 0 ≤ p)
    linarith
  have hpb : b^p ≤ E^P :=
    (Real.rpow_le_rpow_of_exponent_ge' hb.1 (by linarith [hb.2]) (by linarith) hPp).trans
      (Real.rpow_le_rpow hb.1 hbe (by linarith))
  have h₁ : b^p + b/(1-b)*((1-b-k)^p-m) ≤ 2*m := by linarith
  have hpos : 0 < 1-b := by linarith [hb.2]
  have h₀ : b^p + b/(1-b)*((1-b)^p-2*m) ≤ 2*m := by
    rw [div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ hpos]
    unfold halfMassScore at hscore
    nlinarith only [hscore]
  rw [abs_of_neg (sub_neg.mpr hab), neg_sub, scalarB_eq_branches hb]
  exact endpoint_leaf hp ha.1 hab hlin hslope h₀ h₁

end OMA.S_mo_385193.HighHigh
end

section
namespace DyadicCertificate.ExactBoxes
open OMA.S_mo_385193

/-- Semantic inputs shared by the leaf tests. -/
structure LeafContext (z : Box) (p a b m k : ℝ) : Prop where
  inside : z.Has p a b
  pmin : 2*S ≤ z.p.left
  aMin : 0 ≤ z.a.left
  aMax : z.a.right ≤ H
  bMin : 0 ≤ z.b.left
  bMax : z.b.right ≤ H
  hm : valR (params z.p.left z.p.right).m ≤ m
  hk : valR (params z.p.left z.p.right).k ≤ k
  tk : 0 ≤ (params z.p.left z.p.right).k
  kMax : k ≤ 1/2

theorem LeafContext.of_valid {z : Box} {p a b m k : ℝ}
    (valid : Valid z) (inside : z.Has p a b)
    (hm : valR (params z.p.left z.p.right).m ≤ m)
    (hk : valR (params z.p.left z.p.right).k ≤ k)
    (htk : 0 ≤ (params z.p.left z.p.right).k) (hkh : k ≤ 1/2) :
    LeafContext z p a b m k := by
  rcases valid with ⟨hP,_,_,ha,_,hA,hb,_,hB⟩
  exact ⟨inside,hP,ha,hA,hb,hB,hm,hk,htk,hkh⟩

private theorem span_unit {v : Span} {a : ℝ} (h : v.Has a)
    (h₀ : 0 ≤ v.left) (h₁ : v.right ≤ H) :
    a ∈ Set.Icc (0 : ℝ) (1/2) := by
  change valR v.left ≤ a ∧ a ≤ valR v.right at h
  constructor
  · exact (by simpa using (valR_le (x:=0)).mpr h₀ : 0 ≤ valR v.left).trans h.1
  · exact h.2.trans (by simpa using valR_le.mpr h₁)

private theorem branchMax_upper (pw : PowerSound) {v : Span} {t : Params}
    {P : ℤ} {a p m k : ℝ} (hP : 0 ≤ P) (hp : valR P ≤ p)
    (h₀ : 0 ≤ v.left) (h₁ : v.right ≤ H) (ha : v.Has a)
    (hm : valR t.m ≤ m) (hk : valR t.k ≤ k) (htk : 0 ≤ t.k) (hkh : k ≤ 1/2) :
    scalarB p m k a ≤ valR (max (branchBounds P t v).1 (branchBounds P t v).2) := by
  rw [scalarB_eq_branches (span_unit ha h₀ h₁), valR_max]
  obtain ⟨h,h'⟩ := branchBounds_sound pw hP hp h₀ h₁ ha hm hk htk hkh
  exact max_le_max h h'

theorem direct_integer_leaf (pw : PowerSound) {z : Box} {p a b m k : ℝ}
    (h : LeafContext z p a b m k) (hab : a ≤ b)
    (test :
      let t := params z.p.left z.p.right
      let U := branchBounds z.p.left t
      hi (z.b.right-z.a.left) z.p.left + max (U z.a).1 (U z.a).2
        + max (U z.b).1 (U z.b).2 ≤ 2*t.m) :
    |a-b|^p + scalarB p m k a + scalarB p m k b ≤ 2*m := by
  rcases h.inside with ⟨hp,ha,hb⟩
  have p₀ : 0 ≤ z.p.left := by have := h.pmin; have := scale_pos; omega
  have a₀ : 0 ≤ valR z.a.left := by simpa using (valR_le (x:=0)).mpr h.aMin
  have b₁ : valR z.b.right ≤ 1/2 := by simpa using valR_le.mpr h.bMax
  have hp' : (b-a)^p ≤ valR (hi (z.b.right-z.a.left) z.p.left) := by
    apply pow_box_upper pw (sub_nonneg.mpr hab) _ _ p₀ hp.1
    · rw [valR_sub]
      exact sub_le_sub hb.2 ha.1
    · rw [valR_sub]; linarith
  have hA := branchMax_upper pw p₀ hp.1 h.aMin h.aMax ha h.hm h.hk h.tk h.kMax
  have hB := branchMax_upper pw p₀ hp.1 h.bMin h.bMax hb h.hm h.hk h.tk h.kMax
  have htest := valR_le.mpr test
  simp only [valR_add,valR_twice] at htest
  rw [abs_of_nonpos (sub_nonpos.mpr hab),neg_sub]
  exact ((add_le_add (add_le_add hp' hA) hB).trans htest).trans (by linarith [h.hm])

theorem endpoint_integer_leaf (pw : PowerSound) {z : Box} {p a b m k : ℝ}
    (h : LeafContext z p a b m k)
    (hlin : scalarB p m k a ≤ (1-2*m)*a)
    (hscore : halfMassScore p b ≤ 2*m)
    (test :
      let t := params z.p.left z.p.right
      z.a.right < z.b.left ∧
      S-2*t.m ≤ mul z.p.left (lo (z.b.left-z.a.right) (z.p.right-S)) ∧
      hi z.b.right z.p.left + (branchBounds z.p.left t z.b).2 ≤ 2*t.m) :
    |a-b|^p + scalarB p m k a + scalarB p m k b ≤ 2*m := by
  obtain ⟨hgap,hst,hub⟩ := test
  rcases h.inside with ⟨hp,ha,hb⟩
  have p₀ : 0 ≤ z.p.left := by have := h.pmin; have := scale_pos; omega
  have P₂ : 2 ≤ valR z.p.left := by simpa using valR_le.mpr h.pmin
  have q₀ : 0 ≤ z.p.right-S := by
    have hle : z.p.left ≤ z.p.right := valR_le.mp (hp.1.trans hp.2)
    have := h.pmin; have := scale_pos; omega
  have bd : 0 ≤ z.b.right := by
    have hbb : z.b.left ≤ z.b.right := valR_le.mp (hb.1.trans hb.2)
    exact h.bMin.trans hbb
  have hlo := (pw (sub_nonneg.mpr hgap.le) q₀).1
  simp only [valR_sub,valR_scale] at hlo
  have hst' := (valR_le.mpr hst).trans (floor_mul _ _)
  simp only [valR_sub,valR_scale,valR_twice] at hst'
  have hub' := valR_le.mpr hub
  simp only [valR_add,valR_twice] at hub'
  have h₁ := (branchBounds_sound pw p₀ hp.1 h.bMin h.bMax hb h.hm h.hk h.tk h.kMax).2
  apply HighHigh.endpoint_box P₂ hp.1 hp.2 (span_unit ha h.aMin h.aMax)
    (span_unit hb h.bMin h.bMax) ha.2 hb.1 hb.2 (valR_lt.mpr hgap) h.hm hlin hscore h₁
  · exact hst'.trans (mul_le_mul_of_nonneg_left hlo (by linarith))
  · exact (add_le_add (pw bd p₀).2 (le_refl _)).trans hub'

end DyadicCertificate.ExactBoxes
end

section
namespace DyadicCertificate.ExactBoxes

noncomputable def stationary (p : ℝ) := 2/(p+1+Real.sqrt ((p+1)^2+4*p))

theorem stationary_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    stationary y ≤ stationary x := by
  unfold stationary
  have hrad : (x+1)^2+4*x ≤ (y+1)^2+4*y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0≤x+y+2 by linarith)]
  have h := Real.sqrt_le_sqrt hrad
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

theorem stationary_interval {p : ℝ} (hp : 2 ≤ p) :
    stationary p ∈ Set.Icc (0:ℝ) (1/2) := by
  let d := Real.sqrt ((p+1)^2+4*p)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have he : d^2 = (p+1)^2+4*p := Real.sq_sqrt (by nlinarith [sq_nonneg (p+1)])
  have h1 : 1 ≤ d := by nlinarith [sq_nonneg (d-1), mul_self_le_mul_self_iff (show 0≤ d by linarith) (show 0≤1 by norm_num)]
  exact ⟨div_nonneg (by norm_num) (by dsimp [d] at *; positivity),
    (div_le_iff₀ (show 0<p+1+d by linarith)).2 (by linarith)⟩

theorem stationary_root {p : ℝ} (hp : 2 ≤ p) :
    1-(p+1)*stationary p-p*(stationary p)^2=0 := by
  let d := Real.sqrt ((p+1)^2+4*p)
  have hd : d^2 = (p+1)^2+4*p := Real.sq_sqrt (by nlinarith [sq_nonneg (p+1)])
  have hpos : 0 < p+1+d := by linarith [show 0 ≤ d from Real.sqrt_nonneg _]
  change 1-(p+1)*(2/(p+1+d))-p*(2/(p+1+d))^2=0
  field_simp
  nlinarith only [hd]

private theorem scaled_rad {P : ℤ} (hP : 0 ≤ P) :
    Real.sqrt (((P+S)^2+4*P*S).toNat : ℝ)/(S:ℝ) =
      Real.sqrt ((valR P+1)^2+4*valR P) := by
  have hs : 0 < (S:ℝ) := by exact_mod_cast scale_pos
  have hz : 0 ≤ (P+S)^2+4*P*S := by nlinarith [Int.mul_nonneg hP scale_pos.le, sq_nonneg (P+S)]
  have hnat : ((((P+S)^2+4*P*S).toNat:ℕ):ℝ) = ((P:ℝ)+S)^2+4*(P:ℝ)*S := by
    exact_mod_cast Int.toNat_of_nonneg hz
  have hp' : 0 ≤ valR P := by simpa using (valR_le (x:=0)).mpr hP
  rw [← Real.sqrt_sq hs.le, ← Real.sqrt_div (by positivity)]
  congr 1
  rw [hnat]
  unfold valR
  field_simp

theorem uBounds_sound {P : ℤ} (hp : 2*S ≤ P) :
    valR (uBounds P).left ≤ stationary (valR P) ∧ stationary (valR P) ≤ valR (uBounds P).right := by
  let n := ((P+S)^2+4*P*S).toNat
  have hP : 0 ≤ P := by linarith [scale_pos]
  have hp' : 0 ≤ valR P := by simpa using (valR_le (x:=0)).mpr hP
  have hs : 0 < (S:ℝ) := by exact_mod_cast scale_pos
  have b := sqrt_bounds n
  have ql : valR n.sqrt ≤ Real.sqrt ((valR P+1)^2+4*valR P) := by
    rw [← scaled_rad hP]
    exact div_le_div_of_nonneg_right b.1 hs.le
  have qh : Real.sqrt ((valR P+1)^2+4*valR P) ≤ valR (ceilSqrt n) := by
    rw [← scaled_rad hP]
    exact div_le_div_of_nonneg_right b.2 hs.le
  have hpos (j : ℕ) : 0 < P+S+j := by linarith [scale_pos,show (0:ℤ) ≤ j by positivity]
  have hnum : valR (2*S) = 2 := by simp
  constructor
  · apply (floor_div (2*S) (hpos (ceilSqrt n))).trans
    simp only [hnum,valR_add,valR_scale,stationary]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  · apply le_trans _ (ceil_div (2*S) (hpos n.sqrt))
    simp only [hnum,valR_add,valR_scale,stationary]
    have hqn : 0 ≤ valR n.sqrt := div_nonneg (by positivity) hs.le
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

theorem params_stationary {P Q : ℤ} {p : ℝ} (hP : 2*S ≤ P) (hlo : valR P ≤ p) (hhi : p ≤ valR Q) :
    valR (params P Q).l ≤ stationary p ∧ stationary p ≤ valR (params P Q).h := by
  have hQ := hP.trans (valR_le.mp (hlo.trans hhi))
  have hpn : 0 ≤ valR P := by simpa using (valR_le (x:=0)).mpr (by linarith [scale_pos] : 0 ≤ P)
  exact ⟨(uBounds_sound hQ).1.trans (stationary_antitone (hpn.trans hlo) hhi),
    (stationary_antitone hpn hlo).trans (uBounds_sound hP).2⟩

theorem params_l_nonneg {P Q : ℤ} (hQ : 0 ≤ Q) : 0 ≤ (params P Q).l := by
  change 0 ≤ (2*S*S)/(Q+S+_)
  apply Int.ediv_nonneg
  · nlinarith [sq_nonneg S]
  · have hs := scale_pos
    positivity

theorem params_h_le_half {P Q : ℤ} (hP : 2*S ≤ P) : (params P Q).h ≤ H := by
  let n := ((P+S)^2+4*P*S).toNat
  have hS := scale_pos
  have hp0 : 0 ≤ P := by linarith
  have hz : 0 ≤ (P+S)^2+4*P*S := by nlinarith [mul_nonneg hp0 hS.le,sq_nonneg (P+S)]
  have hns : S.toNat^2 ≤ n := by
    dsimp [n]
    zify
    rw [Int.toNat_of_nonneg hS.le,Int.toNat_of_nonneg hz]
    nlinarith [mul_nonneg hS.le hp0,sq_nonneg P]
  have hrt : S ≤ (n.sqrt:ℤ) := by
    have hs : S = (S.toNat:ℤ) := (Int.toNat_of_nonneg hS.le).symm
    conv_lhs => rw [hs]
    exact_mod_cast Nat.le_sqrt'.mpr hns
  have hd : 0 < P+S+n.sqrt := by linarith
  change -((-(2*S*S))/(P+S+n.sqrt)) ≤ H
  apply neg_le_iff_add_nonneg.mpr
  have hH : 2*H=S := by norm_num [H,S]
  have hh : 0 ≤ H := by linarith
  have half : (-H)*(P+S+n.sqrt) ≤ -(2*S*S) := by
    have h := mul_le_mul_of_nonneg_left (show 4*S ≤ P+S+(n.sqrt:ℤ) by linarith) hh
    nlinarith [congrArg (fun z : ℤ => z*S) hH]
  have hh' := (Int.le_ediv_iff_mul_le hd).mpr half
  linarith

end DyadicCertificate.ExactBoxes
end

section
namespace DyadicCertificate.ExactBoxes

private theorem reduced_exponent (p : ℕ) :
    let s := 2^64
    let g := Nat.gcd p s
    (1/2 : ℝ)^((s/g).log2) * ((p/g : ℕ) : ℝ) = (p : ℝ)/s := by
  dsimp only
  let s : ℕ := 2^64
  let g := Nat.gcd p s
  let d := s/g
  change (1/2 : ℝ)^d.log2 * ((p/g : ℕ) : ℝ) = (p : ℝ)/(s : ℝ)
  have hg : g ∣ s := Nat.gcd_dvd_right _ _
  have hgd : g ∣ p := Nat.gcd_dvd_left _ _
  have hd : d ∣ 2^64 := Nat.div_dvd_of_dvd hg
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hlog : d.log2 = k := by rw [he,Nat.log2_eq_log_two,Nat.log_pow (by decide)]
  have cs : (s : ℝ) ≠ 0 := by norm_num [s]
  have cd : (d : ℝ) = 2^k := by exact_mod_cast he
  have cg : (d : ℝ)*g = (s : ℝ) := by exact_mod_cast Nat.div_mul_cancel hg
  have cp : ((p/g : ℕ) : ℝ)*g = (p : ℝ) := by exact_mod_cast Nat.div_mul_cancel hgd
  rw [hlog, div_pow, one_pow, ← cd, ← cp]
  have dn : (d : ℝ) ≠ 0 := cd ▸ (pow_ne_zero _ (by norm_num))
  field_simp
  linear_combination ((p/g : ℕ):ℝ)*(-cg)

theorem power_covers {x p : ℤ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    Covers S (power x p) (((x : ℝ)/S) ^ ((p : ℝ)/S)) := by
  let g := Nat.gcd p.toNat S.toNat
  have h := dyadicRange_covers (s:=S.toNat) (by decide) x.toNat
    (S.toNat/g).log2 (p.toNat/g)
  have he := reduced_exponent p.toNat
  change (1/2 : ℝ)^(S.toNat/g).log2 * ((p.toNat/g : ℕ):ℝ) =
    (p.toNat : ℝ)/(S.toNat : ℝ) at he
  rw [he] at h
  have hs : 0 ≤ S := by decide
  simpa only [power, g, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hp,
    Int.toNat_of_nonneg hs, ← Int.cast_natCast] using h

theorem lo_sound {x p : ℤ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    (lo x p : ℝ)/S ≤ ((x : ℝ)/S)^((p : ℝ)/S) := (power_covers hx hp).2.2.1

theorem hi_sound {x p : ℤ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    ((x : ℝ)/S)^((p : ℝ)/S) ≤ (hi x p : ℝ)/S := (power_covers hx hp).2.2.2

end DyadicCertificate.ExactBoxes
end

section
namespace DyadicCertificate.ExactBoxes

theorem checker_power_sound : PowerSound :=
  fun hx hq => ⟨lo_sound hx hq, hi_sound hx hq⟩

private theorem valR_nonnegative {n : ℤ} (hn : 0 ≤ n) : 0 ≤ valR n := by
  simpa using (valR_le (x:=0)).mpr hn

theorem params_mass_sound {P Q : ℤ} {p m : ℝ} (hP : 2*S ≤ P) (hQ : P ≤ Q)
    (hp : valR P ≤ p) (hq : p ≤ valR Q)
    (hm : m < 1/2) (half : (1/2 : ℝ)^p/2 ≤ m)
    (score : ∀ z ∈ Set.Icc (0:ℝ) (1/2), z*(1-z)^p/(1+z) ≤ m) :
    (0 ≤ (uBounds Q).left) → valR (uBounds Q).left ≤ 1/2 →
    0 ≤ (params P Q).m ∧ valR (params P Q).m ≤ m ∧
    0 ≤ (params P Q).k ∧ valR (params P Q).k ≤ m/(1-2*m) := by
  intro hl0 hl1
  have hs := scale_pos
  have p0 : 0 ≤ P := by omega
  have q0 : 0 ≤ Q := by omega
  have hP2 : 2 ≤ valR P := by simpa using valR_le.mpr hP
  have p2 : 2 ≤ p := hP2.trans hp
  let l := (uBounds Q).left
  have l0 : 0 ≤ l := hl0
  have lR1 : valR l ≤ 1/2 := hl1
  have lR0 := valR_nonnegative l0
  have lHS : l ≤ H := valR_le.mp (by simpa using lR1)
  have denpos : 0 < S+l := by omega
  have bpos : 0 ≤ S-l := by
    have := (valR_lt (x:=H) (y:=S)).mp (by norm_num)
    omega
  have hpow := pow_box_lower (X:=S-l) checker_power_sound (p:=p) (x:=1-valR l) bpos
    (by simp) (by linarith) (by linarith) hq
  have hsco := score (valR l) ⟨lR0,lR1⟩
  have bound := ((floor_mul l (lo (S-l) Q)).trans
    (mul_le_mul_of_nonneg_left hpow lR0))
  have hsc : valR (div (mul l (lo (S-l) Q)) (S+l)) ≤ m := by
    apply (floor_div _ denpos).trans
    rw [valR_add,valR_scale]
    exact (div_le_div_of_nonneg_right bound (by linarith)).trans hsco
  have hhalf := pow_box_lower (X:=H) checker_power_sound (x:=(1/2:ℝ)) (p:=p)
    (by decide) (by simp) (by norm_num) (by linarith) hq
  have flo := (scaled_bounds (lo H Q) (show (0:ℤ)<2 by decide) hs).1
  have flour : valR (lo H Q / 2) ≤ m := by
    change valR (lo H Q / 2) ≤ _ at flo
    apply flo.trans
    have e : (((lo H Q:ℤ):ℝ)/2)/(S:ℝ) = valR (lo H Q)/2 := by unfold valR; ring
    push_cast
    rw [e]
    linarith
  have mcur : valR (params P Q).m ≤ m := by
    change valR (max _ (div (mul l (lo (S-l) Q)) (S+l))) ≤ m
    rw [valR_max]
    exact max_le flour hsc
  have ml0 : 0 ≤ (params P Q).m := by
    change 0 ≤ max (lo H Q / 2) _
    exact (Int.ediv_nonneg (power_covers (show 0≤H by decide) q0).1 (by decide)).trans (le_max_left _ _)
  have mlR0 := valR_nonnegative ml0
  have den : 0 < S-2*(params P Q).m := (valR_lt (x:=0)).mp (by simp; linarith)
  refine ⟨ml0,mcur,Int.ediv_nonneg (mul_nonneg ml0 hs.le) den.le,?_⟩
  apply (floor_div _ den).trans
  rw [valR_sub,valR_twice,valR_scale]
  change valR (params P Q).m / (1-2*valR (params P Q).m) ≤ m/(1-2*m)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

structure ParamsCertified (t : Params) (p m : ℝ) : Prop where
  low_nonneg : 0 ≤ t.l
  low_stationary : valR t.l ≤ stationary p
  stationary_high : stationary p ≤ valR t.h
  high_half : t.h ≤ H
  mass_nonneg : 0 ≤ t.m
  mass_lower : valR t.m ≤ m
  shift_nonneg : 0 ≤ t.k
  shift_lower : valR t.k ≤ m/(1-2*m)

/-- Simultaneous semantic certificate for every field of the actual `params` function. -/
theorem params_certified {P Q : ℤ} {p m : ℝ} (hP : 2*S ≤ P) (hQ : P ≤ Q)
    (hp : valR P ≤ p) (hq : p ≤ valR Q)
    (hm : m < 1/2) (half : (1/2 : ℝ)^p/2 ≤ m)
    (score : ∀ z ∈ Set.Icc (0:ℝ) (1/2), z*(1-z)^p/(1+z) ≤ m) :
    ParamsCertified (params P Q) p m := by
  have hs := scale_pos
  have hP2 : 2 ≤ valR P := by simpa using valR_le.mpr hP
  have st := params_stationary hP hp hq
  have hn := params_l_nonneg (P:=P) (Q:=Q) (by omega)
  have hh := params_h_le_half (Q:=Q) hP
  have hm' := params_mass_sound hP hQ hp hq hm half score hn
    (st.1.trans (stationary_interval (hP2.trans hp)).2)
  exact ⟨hn,st.1,st.2,hh,hm'.1,hm'.2.1,hm'.2.2.1,hm'.2.2.2⟩


end DyadicCertificate.ExactBoxes
end

section
namespace DyadicCertificate.ExactBoxes
open OMA.S_mo_385193

theorem LeafContext.of_scores {z : Box} {p a b m : ℝ}
    (valid : Valid z) (inside : z.Has p a b) (hm : 0 < m) (hm8 : m ≤ 1/8)
    (score : ∀ b ∈ Set.Icc (0:ℝ) (1/2), b*(1-b)^p/(1+b) ≤ m)
    (half : ∀ b ∈ Set.Icc (0:ℝ) (1/2), halfMassScore p b ≤ 2*m) :
    LeafContext z p a b m (m/(1-2*m)) := by
  have hP := valid.1
  have hQ := valid.2.1
  have Q₂ : 2*S ≤ z.p.right := hP.trans hQ
  have P₂ : 2 ≤ valR z.p.right := by simpa using valR_le.mpr Q₂
  have llo : 0 ≤ (uBounds z.p.right).left := by
    change 0 ≤ ((2*S)*S)/(z.p.right+S+ceilSqrt _)
    apply Int.ediv_nonneg (by nlinarith [sq_nonneg S])
    have n : (0:ℤ) ≤ (ceilSqrt ((z.p.right+S)^2+4*z.p.right*S).toNat : ℤ) :=
      Int.natCast_nonneg _
    have := scale_pos
    linarith
  have lhi := (uBounds_sound Q₂).1.trans (stationary_interval P₂).2
  have hj := half (1/2) (by norm_num [Set.mem_Icc])
  have hq : (1/2:ℝ)^p/2 ≤ m := by
    have he : 1-(1/2:ℝ)=1/2 := by norm_num
    simp only [halfMassScore,he] at hj
    linarith
  obtain ⟨_,hm',htk,hk⟩ := params_mass_sound hP hQ inside.1.1 inside.1.2
    (by linarith) hq score llo lhi
  apply LeafContext.of_valid valid inside hm' hk htk
  exact (div_le_iff₀ (by linarith : 0 < 1-2*m)).mpr (by linarith)

end DyadicCertificate.ExactBoxes
end

section
namespace OMA.S_mo_385193.HighHigh

/-- The factorization of the derivative used in the local quadratic enclosure. -/
theorem critical_derivative {p u t : ℝ} (hp : 2 ≤ p) (ht : t ∈ Set.Icc 0 (1/2 : ℝ))
    (hu : 1 - (p+1)*u - p*u^2 = 0) :
    HasDerivAt (fun s : ℝ => s * (1-s)^p / (1+s))
      ((u-t) * ((1-t)^(p-1) * (1+p+p*(t+u))/(1+t)^2)) t := by
  have hbase : 0 < 1-t := by linarith [ht.2]
  have hden : 1+t ≠ 0 := by linarith [ht.1]
  have hpow := ((hasDerivAt_id t).const_sub (1:ℝ)).rpow_const
    (p := p) (Or.inr (by linarith : 1 ≤ p))
  have hd := ((hasDerivAt_id t).mul hpow).div
    ((hasDerivAt_id t).const_add 1) hden
  apply hd.congr_deriv
  dsimp
  have he : (1-t)^p = (1-t)^(p-1)*(1-t) := by
    rw [← Real.rpow_add_one hbase.ne']
    congr 1
    ring
  rw [he]
  field_simp [hden]
  linear_combination hu

theorem critical_deficit {p u z c : ℝ} (hp : 2 ≤ p)
    (hu : 1 - (p+1)*u - p*u^2 = 0)
    (hzu : Set.uIcc u z ⊆ Set.Icc 0 (1/2 : ℝ))
    (hc : ∀ t ∈ Set.uIcc u z, c ≤ (1-t)^(p-1) * (1+p+p*(t+u))/(1+t)^2) :
    c/2*(z-u)^2 ≤ u*(1-u)^p/(1+u) - z*(1-z)^p/(1+z) := by
  apply deficit_of_derivative (f := fun s : ℝ => s*(1-s)^p/(1+s))
    (g := fun t : ℝ => (1-t)^(p-1) * (1+p+p*(t+u))/(1+t)^2) _ hc
  exact fun t ht => critical_derivative hp (hzu ht) hu

end OMA.S_mo_385193.HighHigh
end

section
namespace OMA.S_mo_385193.HighHigh

/-- The real coefficient rounded down by gapOK's first comparison. -/
noncomputable def boxCoeff (P Q l h F G : ℝ) : ℝ :=
  (1-max G h)^(Q-1) * (1+P+P*(min F l+l)) / (1+max G h)^2 / 2 * ((1+F)/(1-F))

noncomputable def boxDist (l h F G : ℝ) : ℝ := max |G-l| |F-h|

theorem boxed_branch_deficit {P Q p m k u l h F G z K B₁ : ℝ}
    (hP : 2 ≤ P) (hPp : P ≤ p) (hpQ : p ≤ Q)
    (hl0 : 0 ≤ l) (hlu : l ≤ u) (huh : u ≤ h) (hh : h ≤ 1/2)
    (hF0 : 0 ≤ F) (hFz : F ≤ z) (hzG : z ≤ G) (hG : G ≤ 1/2)
    (hroot : 1 - (p+1)*u - p*u^2 = 0) (hm : u*(1-u)^p/(1+u) ≤ m)
    (hK : 0 ≤ K) (hcoef : K ≤ boxCoeff P Q l h F G)
    (hb₁ : z/(1-z)*((1-z-k)^p-m) ≤ B₁)
    (hb₁gap : K*(boxDist l h F G)^2 ≤ m-B₁) :
    K*(z-u)^2 ≤ m - scalarB p m k z := by
  let x := min F l
  let y := max G h
  let c := (1-y)^(Q-1) * (1+P+P*(x+l)) / (1+y)^2
  have hx : 0 ≤ x := le_min hF0 hl0
  have hy : y ≤ 1/2 := max_le hG hh
  have hz0 : 0 ≤ z := hF0.trans hFz
  have hz1 : z ≤ 1/2 := hzG.trans hG
  have hu0 : 0 ≤ u := hl0.trans hlu
  have hu1 : u ≤ 1/2 := huh.trans hh
  have hhseg : Set.uIcc u z ⊆ Set.Icc x y := Set.uIcc_subset_Icc
    ⟨(min_le_right F l).trans hlu,huh.trans (le_max_right G h)⟩
    ⟨(min_le_left F l).trans hFz,hzG.trans (le_max_left G h)⟩
  have hy0 : 0 ≤ y := hz0.trans (hzG.trans (le_max_left G h))
  have hP0 : 0 ≤ P := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hby : 0 ≤ 1-y := by linarith
  have cnonneg : 0 ≤ c := by dsimp only [c]; positivity
  have cmin (t : ℝ) (ht : t ∈ Set.uIcc u z) :
      c ≤ (1-t)^(p-1) * (1+p+p*(t+u))/(1+t)^2 := by
    obtain ⟨hxt,hty⟩ := hhseg ht
    have ht0 := hx.trans hxt
    have powle : (1-y)^(Q-1) ≤ (1-t)^(p-1) := by
      apply (Real.rpow_le_rpow_of_exponent_ge (by linarith : 0 < 1-y)
        (by linarith : 1-y ≤ 1) (by linarith : p-1 ≤ Q-1)).trans
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have mult : P*(x+l) ≤ p*(t+u) :=
      mul_le_mul hPp (add_le_add hxt hlu) (add_nonneg hx hl0) (by linarith)
    have hfac : 1+P+P*(x+l) ≤ 1+p+p*(t+u) := by linarith
    have hpown : 0 ≤ (1-y)^(Q-1) := Real.rpow_nonneg (by linarith) _
    have nfac : 0 ≤ 1+p+p*(t+u) := by positivity
    dsimp only [c]
    have dsq : (1+t)^2 ≤ (1+y)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact div_le_div₀ (mul_nonneg (Real.rpow_nonneg (by linarith) _) nfac)
      (mul_le_mul powle hfac (by positivity) (Real.rpow_nonneg (by linarith) _))
      (sq_pos_of_pos (by linarith)) dsq
  have deficit := critical_deficit (hP.trans hPp) hroot
    (fun t ht => ⟨hx.trans (hhseg ht).1, (hhseg ht).2.trans hy⟩) cmin
  have hs : c/2*(z-u)^2 ≤ m - z*(1-z)^p/(1+z) := by linarith
  have hpos : 0 < 1-z := by linarith
  have hden : 0 < 1-F := by linarith
  have ratio : (1+F)/(1-F) ≤ (1+z)/(1-z) := by
    apply (div_le_div_iff₀ hden hpos).mpr
    nlinarith
  have rnonneg : 0 ≤ (1+z)/(1-z) := by positivity
  have rel : m-z/(1-z)*((1-z)^p-2*m) = (m-z*(1-z)^p/(1+z))*((1+z)/(1-z)) := by
    field_simp [hpos.ne', show 1+z ≠ 0 by linarith]
    ring
  change K ≤ c/2*((1+F)/(1-F)) at hcoef
  have b0 : K*(z-u)^2 ≤ m-z/(1-z)*((1-z)^p-2*m) := by
    rw [rel]
    calc
      _ ≤ (c/2*((1+F)/(1-F)))*(z-u)^2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ ≤ (c/2*((1+z)/(1-z)))*(z-u)^2 := by gcongr
      _ = (c/2*(z-u)^2)*((1+z)/(1-z)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs rnonneg
  have hd : |z-u| ≤ boxDist l h F G := by
    apply abs_le.mpr
    constructor
    · have h1 := neg_abs_le (F-h)
      have h2 : |F-h| ≤ boxDist l h F G := le_max_right _ _
      linarith
    · have h1 := le_abs_self (G-l)
      have h2 : |G-l| ≤ boxDist l h F G := le_max_left _ _
      linarith
  have hsq : (z-u)^2 ≤ (boxDist l h F G)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (z-u)) hd 2
  have b1 := (mul_le_mul_of_nonneg_left hsq hK).trans hb₁gap
  rw [scalarB_eq_branches ⟨hz0,hz1⟩]
  rw [le_sub_iff_add_le', ← le_sub_iff_add_le, max_le_iff]
  exact ⟨by linarith, by linarith⟩

end OMA.S_mo_385193.HighHigh
end

section
namespace DyadicCertificate.ExactBoxes
open OMA.S_mo_385193.HighHigh

private theorem ceil_mul (x y : ℤ) : valR x * valR y ≤ valR (mulu x y) :=
  (mul_bounds x y scale_pos).2

private theorem valR_halfFloor (z : ℤ) : valR (z/2) ≤ valR z/2 := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  rw [mul_comm, ← valR_twice]
  exact valR_le.mpr (by omega)

private theorem valR_min (x y : ℤ) : valR (min x y) = min (valR x) (valR y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h, min_eq_left (valR_le.mpr h)]
  · rw [min_eq_right h, min_eq_right (valR_le.mpr h)]

private theorem valR_abs (x : ℤ) : valR |x| = |valR x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h, abs_of_nonneg (by simpa using (valR_le (x:=0)).mpr h)]
  · have h' : valR x ≤ 0 := by simpa using (valR_le (y:=0)).mpr h
    rw [abs_of_nonpos h, abs_of_nonpos h']
    simp [valR, neg_div]

private theorem valR_nonneg {x : ℤ} (h : 0 ≤ x) : 0 ≤ valR x := by
  simpa only [← valR_zero, valR_le] using h

private theorem ceil_sq_den {y : ℤ} (hy : 0 ≤ y) :
    0 < mulu (S+y) (S+y) ∧ (1+valR y)^2 ≤ valR (mulu (S+y) (S+y)) := by
  have h := ceil_mul (S+y) (S+y)
  simp only [valR_add, valR_scale, ← sq] at h
  have hr : 0 < 1 + valR y := by linarith [valR_nonneg hy]
  exact ⟨valR_lt.mp (by simpa only [valR_zero] using lt_of_lt_of_le (sq_pos_of_pos hr) h),h⟩

private theorem coeff_round (pw : PowerSound) {P Q : ℤ} {t : Params} {v : Span}
    (hP : 0 ≤ P) (hQ : S ≤ Q) (hF : 0 ≤ v.left) (hF' : v.left ≤ H)
    (hG : 0 ≤ v.right) (hG' : v.right ≤ H) (hl : 0 ≤ t.l)
    (hh : 0 ≤ t.h) (hh' : t.h ≤ H) :
    let x := min v.left t.l
    let y := max v.right t.h
    let deriv := S+P+mul P (x+t.l)
    let c := div (mul (lo (S-y) (Q-S)) deriv) (mulu (S+y) (S+y)) / 2
    valR (mul c (div (S+v.left) (S-v.left))) ≤
      boxCoeff (valR P) (valR Q) (valR t.l) (valR t.h) (valR v.left) (valR v.right) := by
  let x := min v.left t.l
  let y := max v.right t.h
  let deriv := S+P+mul P (x+t.l)
  let c := div (mul (lo (S-y) (Q-S)) deriv) (mulu (S+y) (S+y)) / 2
  have hx : 0 ≤ x := le_min hF hl
  have hy : 0 ≤ y := le_trans hG (le_max_left _ _)
  have hH : H < S := by norm_num [H,S]
  have hyS : y < S := (max_le hG' hh').trans_lt hH
  have hs := scale_pos
  have hder : 0 ≤ deriv := by
    change 0 ≤ S+P+(P*(x+t.l))/S
    positivity
  have hder' : valR deriv ≤ 1+valR P + valR P*(valR x + valR t.l) := by
    dsimp only [deriv]
    simp only [valR_add, valR_scale]
    linarith only [show valR (mul P (x+t.l)) ≤ valR P * (valR x+valR t.l) by
      simpa only [valR_add] using floor_mul P (x+t.l)]
  have hlo := (pw (sub_nonneg.mpr hyS.le) (sub_nonneg.mpr hQ)).1
  simp only [valR_sub, valR_scale] at hlo
  have hr0 : 0 ≤ 1-valR y := by
    have h := valR_le.mpr hyS.le
    simpa using sub_nonneg.mpr h
  have hpow := Real.rpow_nonneg hr0 (valR Q-1)
  have hnum := (floor_mul (lo (S-y) (Q-S)) deriv).trans
    (mul_le_mul hlo hder' (valR_nonneg hder) hpow)
  obtain ⟨hden,hdensq⟩ := ceil_sq_den hy
  have hnum' : 0 ≤ (1-valR y)^(valR Q-1) * (1+valR P+valR P*(valR x+valR t.l)) :=
    mul_nonneg hpow ((valR_nonneg hder).trans hder')
  have hdiv := (floor_div (mul (lo (S-y) (Q-S)) deriv) hden).trans
    (div_le_div₀ hnum' hnum (sq_pos_of_pos (by linarith [valR_nonneg hy])) hdensq)
  let cf := (1-valR y)^(valR Q-1)*(1+valR P+valR P*(valR x+valR t.l))/(1+valR y)^2/2
  have hc : valR c ≤ cf := (valR_halfFloor _).trans (div_le_div_of_nonneg_right hdiv (by norm_num))
  have hcf : 0 ≤ cf := div_nonneg (div_nonneg hnum' (sq_nonneg _)) (by norm_num)
  have hFS := hF'.trans_lt hH
  have hpos := sub_pos.mpr hFS
  have hrat := floor_div (S+v.left) hpos
  simp only [valR_add,valR_sub,valR_scale] at hrat
  have hrat0 : 0 ≤ div (S+v.left) (S-v.left) := Int.ediv_nonneg
    (mul_nonneg (add_nonneg hs.le hF) hs.le) hpos.le
  change valR (mul c (div (S+v.left) (S-v.left))) ≤ _
  apply (floor_mul _ _).trans
  have hh := mul_le_mul hc hrat (valR_nonneg hrat0) hcf
  simpa only [cf,x,y,valR_min,valR_max,boxCoeff] using hh

/-- Soundness of both accepting comparisons in a single gapOK test. -/
theorem gapOK_bounds (pw : PowerSound) {P Q K b₁ : ℤ} {t : Params} {v : Span}
    (hP : 0 ≤ P) (hQ : S ≤ Q) (hK : 0 ≤ K)
    (hF : 0 ≤ v.left) (hF' : v.left ≤ H)
    (hG : 0 ≤ v.right) (hG' : v.right ≤ H)
    (hl : 0 ≤ t.l) (hh : 0 ≤ t.h) (hh' : t.h ≤ H)
    (hok : gapOK P Q K t v b₁ = true) :
    valR K ≤ boxCoeff (valR P) (valR Q) (valR t.l) (valR t.h) (valR v.left) (valR v.right) ∧
    valR K * boxDist (valR t.l) (valR t.h) (valR v.left) (valR v.right)^2 ≤ valR t.m-valR b₁ := by
  simp only [gapOK, decide_eq_true_eq] at hok
  refine ⟨(valR_le.mpr hok.1).trans (coeff_round pw hP hQ hF hF' hG hG' hl hh hh'),?_⟩
  let d := max |v.right-t.l| |v.left-t.h|
  have hd : valR d = boxDist (valR t.l) (valR t.h) (valR v.left) (valR v.right) := by
    simp only [d, valR_max, valR_abs, valR_sub, boxDist]
  rw [← hd,sq]
  have hmul := (mul_le_mul_of_nonneg_left (ceil_mul d d) (valR_nonneg hK)).trans
    (ceil_mul K (mulu d d))
  exact hmul.trans (by simpa only [valR_sub] using valR_le.mpr hok.2)
end DyadicCertificate.ExactBoxes
end

section
namespace DyadicCertificate.ExactBoxes
open OMA.S_mo_385193 OMA.S_mo_385193.HighHigh

/-- Semantic soundness of the integer classifier's quadratic accepting branch. -/
theorem quadratic_integer_leaf (pw : PowerSound) {z : Box} {p a b m k u : ℝ}
    (h : LeafContext z p a b m k) (hab : a ≤ b)
    (hl₀ : 0 ≤ (params z.p.left z.p.right).l)
    (hlo : valR (params z.p.left z.p.right).l ≤ u)
    (hhi : u ≤ valR (params z.p.left z.p.right).h)
    (hmax : (params z.p.left z.p.right).h ≤ H)
    (hroot : 1-(p+1)*u-p*u^2 = 0) (hm : u*(1-u)^p/(1+u) ≤ m)
    (test :
      let P := z.p.left
      let Q := z.p.right
      let t := params P Q
      let K := 2*hi (z.b.right-z.a.left) (P-2*S)
      ((gapOK P Q K t z.a (branchBounds P t z.a).2) &&
        (gapOK P Q K t z.b (branchBounds P t z.b).2)) = true) :
    |a-b|^p + scalarB p m k a + scalarB p m k b ≤ 2*m := by
  let P := z.p.left
  let Q := z.p.right
  let t := params P Q
  let K := 2*hi (z.b.right-z.a.left) (P-2*S)
  have ht : gapOK P Q K t z.a (branchBounds P t z.a).2 = true ∧
      gapOK P Q K t z.b (branchBounds P t z.b).2 = true := Bool.and_eq_true_iff.mp test
  rcases h.inside with ⟨hp,ha,hb⟩
  have P₂ : 2 ≤ valR P := by simpa only [P,valR_twice,valR_scale,mul_one] using (valR_le.mpr h.pmin)
  have PQ : P ≤ Q := valR_le.mp (hp.1.trans hp.2)
  have Pmin : 2*S ≤ P := h.pmin
  have hs := scale_pos
  have P₀ : 0 ≤ P := by omega
  have Qmin : S ≤ Q := by omega
  have Qp := hp.2
  change p ≤ valR Q at Qp
  have hL : 0 ≤ valR t.l := by simpa using (valR_le (x:=0)).mpr hl₀
  have hℎ : valR t.h ≤ 1/2 := by simpa using valR_le.mpr hmax
  have hh₀ : 0 ≤ t.h := valR_le.mp (by simpa using hL.trans (hlo.trans hhi))
  have a₀ : 0 ≤ valR z.a.left := by simpa using (valR_le (x:=0)).mpr h.aMin
  have b₁ : valR z.b.right ≤ 1/2 := by simpa using valR_le.mpr h.bMax
  have hd : (b-a)^(p-2) ≤ valR (hi (z.b.right-z.a.left) (P-2*S)) := by
    apply pow_box_upper pw (sub_nonneg.mpr hab)
    · rw [valR_sub]; exact sub_le_sub hb.2 ha.1
    · rw [valR_sub]; linarith
    · omega
    · simp only [valR_sub,valR_twice,valR_scale,mul_one]
      exact sub_le_sub_right hp.1 2
  have hK : 2*(b-a)^(p-2) ≤ valR K := by
    simp only [K,valR_twice]
    linarith
  have K₀ : 0 ≤ valR K := (mul_nonneg (by norm_num) (Real.rpow_nonneg (sub_nonneg.mpr hab) _)).trans hK
  have Ki : 0 ≤ K := valR_le.mp (by simpa using K₀)
  have gap {v : Span} {s : ℝ} (hv : v.Has s) (v₀ : 0 ≤ v.left) (v₁ : v.right ≤ H)
      (ok : gapOK P Q K t v (branchBounds P t v).2 = true) :
      valR K*(s-u)^2 ≤ m - scalarB p m k s := by
    have vord := valR_le.mp (hv.1.trans hv.2)
    obtain ⟨gc,gg⟩ := gapOK_bounds pw P₀ Qmin Ki v₀ (vord.trans v₁)
      (v₀.trans vord) v₁ hl₀ hh₀ hmax ok
    have br := (branchBounds_sound pw P₀ hp.1 v₀ v₁ hv h.hm h.hk h.tk h.kMax).2
    exact boxed_branch_deficit (F:=valR v.left) (G:=valR v.right) P₂ hp.1 hp.2 hL hlo hhi hℎ
      (by simpa using (valR_le (x:=0)).mpr v₀) hv.1 hv.2 (by simpa using valR_le.mpr v₁)
      hroot hm K₀ gc br (gg.trans (sub_le_sub_right h.hm _))
  rw [abs_of_nonpos (sub_nonpos.mpr hab),neg_sub]
  exact quadratic_leaf (P₂.trans hp.1) hab hK (gap ha h.aMin h.aMax ht.1)
    (gap hb h.bMin h.bMax ht.2)

theorem quadratic_leaf_of_scores (pw : PowerSound) {z : Box} {p a b m k : ℝ}
    (h : LeafContext z p a b m k) (hab : a ≤ b)
    (score : ∀ b ∈ Set.Icc (0:ℝ) (1/2), b*(1-b)^p/(1+b) ≤ m)
    (test :
      let P := z.p.left
      let Q := z.p.right
      let t := params P Q
      let K := 2*hi (z.b.right-z.a.left) (P-2*S)
      ((gapOK P Q K t z.a (branchBounds P t z.a).2) &&
        (gapOK P Q K t z.b (branchBounds P t z.b).2)) = true) :
    |a-b|^p + scalarB p m k a + scalarB p m k b ≤ 2*m := by
  rcases h.inside.1 with ⟨hp,hq⟩
  have P₂ : 2 ≤ valR z.p.left := by simpa using valR_le.mpr h.pmin
  have p₂ := P₂.trans hp
  obtain ⟨hl,hh⟩ := params_stationary h.pmin hp hq
  change p ≤ valR z.p.right at hq
  have q0 : 0 ≤ z.p.right := valR_le.mp (by simp only [valR_zero]; linarith)
  exact quadratic_integer_leaf pw h hab (params_l_nonneg q0) hl hh
    (params_h_le_half h.pmin) (stationary_root p₂) (score _ (stationary_interval p₂)) test

end DyadicCertificate.ExactBoxes
end

section
namespace OMA.S_mo_385193

theorem shifted_peak_ratio {p m k b : ℝ} (hp : 2 ≤ p)
    (hscore : ∀ a ∈ Set.Icc (0 : ℝ) (1/2), a*(1-a)^p/(1+a) ≤ m)
    (hk : 0 ≤ k) (hk1 : k < 1) (hb0 : 0 ≤ b) (hb : b ≤ 1-k) :
    b*(1-b-k)^p ≤ m * ((1+1/(p+1))/(1+(p+1)*k)) := by
  have h1 : 0 < p+1 := by linarith
  have h2 : 0 < p+2 := by linarith
  have hden : 0 < 1+(p+1)*k := by positivity
  have hr : 0 ≤ (p/(p+1))^p := Real.rpow_nonneg (div_nonneg (by linarith) h1.le) p
  have hu := shifted_power_peak (by linarith : 1 ≤ p) (by linarith : 0 ≤ 1-k) hb0 hb
  rw [show 1-k-b = 1-b-k by ring] at hu
  have hl := mass_lower_witness hp hscore
  have hf := shift_factor_le hp hk hk1
  have factor : 0 ≤ (1+1/(p+1))/(1+(p+1)*k) := by positivity
  calc
    _ ≤ _ := hu
    _ ≤ (1/(1+(p+1)*k)) * (p/(p+1))^p/(p+1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf hr) h1.le
    _ = (p/(p+1))^p/(p+2) * ((1+1/(p+1))/(1+(p+1)*k)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hl factor

end OMA.S_mo_385193
end

section
namespace OMA.S_mo_385193.HighHigh

private theorem tail_coeff {p u t : ℝ} (hp : 17 ≤ p)
    (ht : t ∈ Set.Icc 0 (1/2 : ℝ)) (hu : 0 ≤ u) :
    4 * (1/2 : ℝ)^(p-2) ≤ (1-t)^(p-1) * (1+p+p*(t+u))/(1+t)^2 := by
  let r := (1/2 : ℝ)^(p-2)
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have h1 : (1/2 : ℝ)^(p-1) = r*(1/2) := by
    dsimp [r]
    rw [← Real.rpow_add_one (by norm_num : (1/2 : ℝ) ≠ 0)]
    congr 1
    ring
  have hbase := Real.rpow_le_rpow (show 0 ≤ (1/2 : ℝ) by norm_num)
    (show 1/2 ≤ 1-t by linarith [ht.2]) (show 0 ≤ p-1 by linarith)
  rw [h1] at hbase
  have hcoef : (18 : ℝ) ≤ 1+p+p*(t+u) := by nlinarith [mul_nonneg (show 0≤p by linarith) (add_nonneg ht.1 hu)]
  have hnum := mul_le_mul hbase hcoef (by norm_num : (0:ℝ) ≤ 18) (Real.rpow_nonneg (by linarith [ht.2] : 0 ≤ 1-t) _)
  have hd : (1+t)^2 ≤ (3/2 : ℝ)^2 := by nlinarith [mul_nonneg (show 0 ≤ 1/2-t by linarith [ht.2]) (show 0 ≤ 5/2+t by linarith [ht.1])]
  apply (le_div_iff₀ (by nlinarith [ht.1,sq_nonneg t] : 0 < (1+t)^2)).2
  change 4*r*(1+t)^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hd hr]

theorem tail_B0 {p m u a : ℝ} (hp : 17 ≤ p)
    (hu : u ∈ Set.Icc 0 (1/2 : ℝ)) (ha : a ∈ Set.Icc 0 (1/2 : ℝ))
    (hroot : 1 - (p+1)*u - p*u^2 = 0)
    (hm : u*(1-u)^p/(1+u) ≤ m) :
    2*(1/2 : ℝ)^(p-2)*(a-u)^2 ≤ m - a/(1-a)*((1-a)^p-2*m) := by
  have hi : Set.uIcc u a ⊆ Set.Icc 0 (1/2 : ℝ) := Set.uIcc_subset_Icc hu ha
  have hg := critical_deficit (show 2≤p by linarith) hroot hi
    (fun t ht => tail_coeff hp (hi ht) hu.1)
  have gap : 2*(1/2 : ℝ)^(p-2)*(a-u)^2 ≤ m-a*(1-a)^p/(1+a) := by linarith
  have pos : 0 ≤ m-a*(1-a)^p/(1+a) :=
    le_trans (by positivity : 0 ≤ 2*(1/2 : ℝ)^(p-2)*(a-u)^2) gap
  have rat : 1 ≤ (1+a)/(1-a) := (le_div_iff₀ (by linarith [ha.2])).2 (by linarith [ha.1])
  calc
    _ ≤ m-a*(1-a)^p/(1+a) := gap
    _ ≤ (1+a)/(1-a) * (m-a*(1-a)^p/(1+a)) := le_mul_of_one_le_left pos rat
    _ = _ := by
      field_simp [show 1+a≠0 by linarith [ha.1], show 1-a≠0 by linarith [ha.2]]
      ring

theorem tail_small_power {p : ℝ} (hp : 17 ≤ p) :
    (1/2 : ℝ)^(p-2)/2 ≤ 1/(27*(p+2)) := by
  have hb := one_add_mul_self_le_rpow_one_add (s := (1:ℝ)) (by norm_num) (p := p-16) (by linarith)
  norm_num at hb
  have hsplit : (2:ℝ)^(p-2) = 16384*2^(p-16) := by
    rw [show p-2 = (14:ℝ)+(p-16) by ring, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [Real.div_rpow (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 2), Real.one_rpow]
  have hpos : (0:ℝ) < 2^(p-2) := Real.rpow_pos_of_pos (by norm_num) _
  rw [div_div]
  apply (one_div_le_one_div_of_le (by linarith : 0 < 27*(p+2)))
  rw [hsplit]
  linarith

/-- The shifted-power deficit when its maximum is bounded by the elementary
ratio of the two endpoint scores. -/
theorem tail_B1 {p m k a u : ℝ} (hp : 17 ≤ p)
    (ha : a ∈ Set.Icc 0 (1/2 : ℝ)) (hu : u ∈ Set.Icc 0 (1/2 : ℝ))
    (hm : 1/(3*(p+2)) ≤ m) (hk : m ≤ k)
    (hpeak : a*(1-a-k)^p ≤ m*((1+1/(p+1))/(1+(p+1)*k))) :
    2*(1/2 : ℝ)^(p-2)*(a-u)^2 ≤ m - a/(1-a)*((1-a-k)^p-m) := by
  have hm' : 0 ≤ m := le_trans (by positivity : 0 ≤ 1/(3*(p+2))) hm
  have hmul := (div_le_iff₀ (show 0 < 3*(p+2) by linarith)).mp hm
  have hk' := mul_le_mul_of_nonneg_left hk (show 0≤p+1 by linarith)
  have hprod : (1:ℝ)/4 ≤ (p+1)*k := by
    by_contra! h
    have hmlt : m < 1/12 := by nlinarith [mul_nonneg (by linarith : 0≤p-17) hm']
    nlinarith
  have hsmall : 1/(p+1) ≤ (1:ℝ)/18 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hratio : (1+1/(p+1))/(1+(p+1)*k) ≤ 8/9 := by
    apply (div_le_iff₀ (by linarith : 0 < 1+(p+1)*k)).2
    linarith
  have hn : m/9 ≤ m-a*(1-a-k)^p := by
    linarith [hpeak.trans (mul_le_mul_of_nonneg_left hratio hm')]
  have hgap : m/9 ≤ (m-a*(1-a-k)^p)/(1-a) := by
    apply (le_div_iff₀ (by linarith [ha.2])).2
    nlinarith [mul_nonneg hm' ha.1]
  have hdist : (a-u)^2 ≤ (1/2 : ℝ)^2 := by
    nlinarith [mul_nonneg (show 0≤1/2-(a-u) by linarith [ha.2,hu.1])
                          (show 0≤1/2+(a-u) by linarith [ha.1,hu.2])]
  have hv : 1/(27*(p+2)) = (1/(3*(p+2)))/9 := by rw [div_div]; congr 1; ring
  calc
    _ ≤ 2*(1/2 : ℝ)^(p-2)*(1/2)^2 := mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = (1/2 : ℝ)^(p-2)/2 := by ring
    _ ≤ 1/(27*(p+2)) := tail_small_power hp
    _ ≤ m/9 := by rw [hv]; linarith
    _ ≤ (m-a*(1-a-k)^p)/(1-a) := hgap
    _ = _ := by field_simp [show 1-a≠0 by linarith [ha.2]]; ring

/-- Large-exponent high/high estimate for the two branches of the potential. -/
theorem tail_high_high {p m k u a b : ℝ} (hp : 17 ≤ p) (hab : a ≤ b)
    (ha : a ∈ Set.Icc 0 (1/2 : ℝ)) (hb : b ∈ Set.Icc 0 (1/2 : ℝ))
    (hu : u ∈ Set.Icc 0 (1/2 : ℝ)) (hroot : 1-(p+1)*u-p*u^2 = 0)
    (hscore : u*(1-u)^p/(1+u) ≤ m) (hm : 1/(3*(p+2)) ≤ m) (hk : m ≤ k)
    (hpeak : ∀ z ∈ Set.Icc 0 (1/2 : ℝ),
      z*(1-z-k)^p ≤ m*((1+1/(p+1))/(1+(p+1)*k))) :
    (b-a)^p + max (a/(1-a)*((1-a)^p-2*m)) (a/(1-a)*((1-a-k)^p-m)) +
      max (b/(1-b)*((1-b)^p-2*m)) (b/(1-b)*((1-b-k)^p-m)) ≤ 2*m := by
  have bracket (z : ℝ) (hz : z ∈ Set.Icc 0 (1/2 : ℝ)) :
      2*(1/2 : ℝ)^(p-2)*(z-u)^2 ≤
      m-max (z/(1-z)*((1-z)^p-2*m)) (z/(1-z)*((1-z-k)^p-m)) := by
    rcases le_total (z/(1-z)*((1-z)^p-2*m)) (z/(1-z)*((1-z-k)^p-m)) with h | h
    · rw [max_eq_right h]; exact tail_B1 hp hz hu hm hk (hpeak z hz)
    · rw [max_eq_left h]; exact tail_B0 hp hu hz hroot hscore
  apply quadratic_leaf (by linarith) hab _ (bracket a ha) (bracket b hb)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hab)
    (by linarith [hb.2,ha.1]) (by linarith)) (by norm_num)

end OMA.S_mo_385193.HighHigh
end

section
namespace OMA.S_mo_385193

/-- The scalar bound for ordered pairs in the full analytic tail. -/
theorem high_high_of_seventeen {p m a b : ℝ} (hp : 17 ≤ p) (hm : 0 < m) (hm8 : m ≤ 1/8)
    (hf : ∀ z ∈ Set.Icc (0:ℝ) (1/2), z*(1-z)^p/(1+z) ≤ m)
    (ha : a ∈ Set.Icc 0 (1/2 : ℝ)) (hb : b ∈ Set.Icc 0 (1/2 : ℝ)) (hab : a ≤ b) :
    |a-b|^p + scalarB p m (m/(1-2*m)) a + scalarB p m (m/(1-2*m)) b ≤ 2*m := by
  let d := Real.sqrt ((p+1)^2+4*p)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd : d^2 = (p+1)^2+4*p := Real.sq_sqrt (by nlinarith [sq_nonneg (p+1)])
  have hden : 0 < p+1+d := by linarith
  let u := 2/(p+1+d)
  have hu : u ∈ Set.Icc (0:ℝ) (1/2) := by
    refine ⟨div_nonneg (by norm_num) hden.le, (div_le_iff₀ hden).mpr ?_⟩
    linarith
  have hroot : 1-(p+1)*u-p*u^2=0 := by
    dsimp only [u]
    field_simp
    nlinarith only [hd]
  let k := m/(1-2*m)
  have hmden : 0 < 1-2*m := by linarith
  have hk0 : 0 ≤ k := div_nonneg hm.le hmden.le
  have hk : m ≤ k := (le_div_iff₀ hmden).mpr (by nlinarith [sq_nonneg m])
  have hk' : k ≤ 1/2 := (div_le_iff₀ hmden).mpr (by linarith)
  have hcoarse := mass_lower_of_scores (by linarith : 2 ≤ p) hf
  have hl : 1/(3*(p+2)) ≤ m := by
    apply le_trans _ hcoarse
    exact one_div_le_one_div_of_le (mul_pos (Real.exp_pos _) (by linarith))
      (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by linarith))
  rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, scalarB_eq_branches ha, scalarB_eq_branches hb]
  apply HighHigh.tail_high_high hp hab ha hb hu hroot (hf u hu) hl hk
  intro z hz
  exact shifted_peak_ratio (by linarith) hf hk0 (by linarith) hz.1 (by linarith [hz.2])

/-- The original quantified optimization holds for every real exponent at least seventeen. -/
theorem main_of_seventeen_le (p : ℝ) (hp : 17 ≤ p) :
    ∃ x ∈ Set.Icc (1/2:ℝ) 1, ∃ q ∈ Set.Icc (0:ℝ) 1,
      Admissible (threeLevels x q) ∧
      ∀ w : Law, Admissible w → spread p w ≤ spread p (threeLevels x q) := by
  apply main_of_high_high p (by linarith)
  intro m hm hm8 hf _ a ha b hb
  rcases le_total a b with h | h
  · exact high_high_of_seventeen hp hm hm8 hf ha hb h
  · have h' := high_high_of_seventeen hp hm hm8 hf hb ha h
    rw [abs_sub_comm] at h'
    linarith only [h']

end OMA.S_mo_385193
end

section
namespace OMA.S_mo_385193

/-- On the subquadratic interval the original extremal problem has the
explicit optimizer with equal masses at 1/2 and 1. -/
theorem main_subquadratic : ∀ p : ℝ, 1 < p → p ≤ 2 →
    ∃ x ∈ Set.Icc (1 / 2 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1,
      Admissible (threeLevels x q) ∧
      ∀ w : Law, Admissible w → spread p w ≤ spread p (threeLevels x q) := by
  intro p hp hp2
  refine ⟨1/2, by norm_num [Set.mem_Icc], 1/2, by norm_num [Set.mem_Icc],
    halfCandidate_admissible, ?_⟩
  intro w hw
  rw [halfCandidate_spread]
  exact spread_le_half_rpow hw (by linarith) hp2

end OMA.S_mo_385193
end

section
namespace OMA.S_mo_385193
open DyadicCertificate.ExactBoxes

/-- Pointwise comparison for an ordered high/high pair. -/
def OrderedGoal (p a b : ℝ) : Prop :=
  ∀ m : ℝ, 0 < m → m ≤ 1/8 →
    (∀ t ∈ Set.Icc (0:ℝ) (1/2), t*(1-t)^p/(1+t) ≤ m) →
    (∀ t ∈ Set.Icc (0:ℝ) (1/2), halfMassScore p t ≤ 2*m) →
    a ≤ b → |a-b|^p + scalarB p m (m/(1-2*m)) a + scalarB p m (m/(1-2*m)) b ≤ 2*m

theorem accepted_sound (z : Box) (ok : (classify z).isSome = true)
    (p a b : ℝ) (inside : z.Has p a b) : OrderedGoal p a b := by
  intro m hm hm8 hf hQ hab
  have valid := valid_of_accepted ok
  have ctx := LeafContext.of_scores valid inside hm hm8 hf hQ
  have hp : 2 ≤ p := (by simpa using valR_le.mpr valid.1 : 2 ≤ valR z.p.left).trans inside.1.1
  have spos {v : Span} {x : ℝ} (h : v.Has x) (h₀ : 0 ≤ v.left) (h₁ : v.right ≤ H) :
      x ∈ Set.Icc (0:ℝ) (1/2) := by
    exact ⟨(by simpa using (valR_le (x:=0)).mpr h₀ : 0 ≤ valR v.left).trans h.1,
      h.2.trans (by simpa using valR_le.mpr h₁ : valR v.right ≤ 1/2)⟩
  have ha := spos inside.2.1 ctx.aMin ctx.aMax
  have hb := spos inside.2.2 ctx.bMin ctx.bMax
  have hd : 0 < 1-2*m := by linarith
  have hmk : m ≤ m/(1-2*m) := (le_div_iff₀ hd).mpr (by nlinarith [sq_nonneg m])
  have env := scalar_envelope hp hm.le hmk (displacement_lower hp hm8 hf) ctx.kMax hf
    (mass_lower_witness hp hf)
  rcases accepted_cases ok with diag | direct | endpoint | quad
  · have he : a=b := hab.antisymm ((inside.2.2.2.trans (valR_le.mpr diag)).trans inside.2.1.1)
    subst b
    simp only [sub_self, abs_zero, Real.zero_rpow (show p≠0 by linarith), zero_add]
    linarith [(env a ha).2]
  · exact direct_integer_leaf checker_power_sound ctx hab direct
  · exact endpoint_integer_leaf checker_power_sound ctx (env a ha).1 (hQ b hb) endpoint
  · have bounds := params_stationary valid.1 inside.1.1 inside.1.2
    apply quadratic_integer_leaf checker_power_sound ctx hab
      (params_l_nonneg (by have := valid.1.trans valid.2.1; have := scale_pos; omega))
      bounds.1 bounds.2 (params_h_le_half valid.1) (stationary_root hp)
      (hf _ (stationary_interval hp))
    exact Bool.and_eq_true_iff.mpr quad

theorem main_of_cover
    (cover : ∀ p a b, root.Has p a b → OrderedGoal p a b) :
    ∀ p : ℝ, 1 < p →
      ∃ x ∈ Set.Icc (1/2:ℝ) 1, ∃ q ∈ Set.Icc (0:ℝ) 1,
        Admissible (threeLevels x q) ∧
        ∀ w : Law, Admissible w → spread p w ≤ spread p (threeLevels x q) := by
  intro p hp
  rcases le_total p 2 with h | h
  · exact main_subquadratic p hp h
  rcases le_total 17 p with h' | h'
  · exact main_of_seventeen_le p h'
  apply main_of_high_high p h
  intro m hm hm8 hf hQ a ha b hb
  rcases le_total a b with ab | ab
  · exact cover p a b (root_covers h h' ha hb) m hm hm8 hf hQ ab
  · have v := cover p b a (root_covers h h' hb ha) m hm hm8 hf hQ ab
    rw [abs_sub_comm] at v
    linarith only [v]

theorem main_of_finite_check (n : ℕ) (h : verify n root = true) :
    ∀ p : ℝ, 1 < p →
      ∃ x ∈ Set.Icc (1/2:ℝ) 1, ∃ q ∈ Set.Icc (0:ℝ) 1,
        Admissible (threeLevels x q) ∧
        ∀ w : Law, Admissible w → spread p w ≤ spread p (threeLevels x q) := by
  exact main_of_cover (fun _ _ _ hx => verify_sound accepted_sound n root h hx)

end OMA.S_mo_385193
end

section
namespace DyadicCertificate.ExactBoxes.GradBoxes

def shift {α : Type} [Zero α] (i : Bool) (k : α) : α := if i then k else 0
def charge {α : Type} [Mul α] [OfNat α 2] (i : Bool) (m : α) := if i then m else 2*m

noncomputable def bfun (α μ κ : ℝ) (i : Bool) (x : ℝ) : ℝ :=
  x/(1-x)*((2*(1-x-shift i κ))^α-charge i μ)

def normMass (P Q : ℤ) : ℤ :=
  let l := (params P Q).l
  max H (div (mul l (lo (2*(S-l)) P)) (S+l))

def baseAt (P Q : ℤ) (i : Bool) (x : ℤ) : ℤ :=
  2*(S-x-shift i (params P Q).k)

def exponents (P Q : ℤ) (v : Span) (i : Bool) : List ℤ :=
  if S ≤ baseAt P Q i v.right then [Q]
  else if baseAt P Q i v.left < S then [P] else [P,Q]

def pointBound (P Q x : ℤ) (i : Bool) (α : ℤ) : ℤ :=
  ceilQuot (x*(hi (baseAt P Q i x) α - charge i (normMass P Q))) (S-x)

def derivBounds (P Q : ℤ) (v : Span) (i : Bool) (α : ℤ) : ℤ × ℤ :=
  let zL := lo (baseAt P Q i v.right) α - charge i (normMass P Q)
  let zH := hi (baseAt P Q i v.left) α - charge i (normMass P Q)
  let denL := S-(if 0 ≤ zL then v.left else v.right)
  let denH := S-(if 0 ≤ zH then v.right else v.left)
  let lower := zL*S*S/(denL*denL)
  let upper := ceilQuot (zH*S*S) (denH*denH)
  (lower - mulu (divu v.right (S-v.right)) (mulu (2*α) (hi (baseAt P Q i v.left) (α-S))),
   upper - mul (div v.left (S-v.left)) (mul (2*α) (lo (baseAt P Q i v.right) (α-S))))

def costSlope (z : Box) : ℤ × ℤ :=
  let P := z.p.left
  (mul (2*P) (lo (2*(z.b.left-z.a.right)) (P-S)),
   mulu (2*P) (hi (2*(z.b.right-z.a.left)) (P-S)))

def slopeA (z : Box) (i : Bool) (α : ℤ) : ℤ × ℤ :=
  let t := derivBounds z.p.left z.p.right z.a i α
  (t.1-(costSlope z).2, t.2-(costSlope z).1)

def slopeB (z : Box) (j : Bool) (β : ℤ) : ℤ × ℤ :=
  let t := derivBounds z.p.left z.p.right z.b j β
  (t.1+(costSlope z).1, t.2+(costSlope z).2)

def endAt (v : Span) (g : Bool) := if g then v.right else v.left
def penalty (v : Span) (g : Bool) (s : ℤ × ℤ) : ℤ :=
  mulu (v.right-v.left) (max 0 (if g then -s.1 else s.2))

def cornerOK (z : Box) (i j : Bool) (α β : ℤ) (g h : Bool) : Bool :=
  let P := z.p.left
  let Q := z.p.right
  let x := endAt z.a g
  let y := endAt z.b h
  decide (hi (2*(y-x)) P + pointBound P Q x i α + pointBound P Q y j β
    + penalty z.a g (slopeA z i α) + penalty z.b h (slopeB z j β) ≤ 2*normMass P Q)

def gradient (z : Box) : Bool :=
  decide (Valid z ∧ z.a.right ≤ z.b.left) &&
    [false,true].all (fun i =>
    (exponents z.p.left z.p.right z.a i).all (fun α =>
    [false,true].all (fun j =>
    (exponents z.p.left z.p.right z.b j).all (fun β =>
    [false,true].any (fun g => [false,true].any (fun h => cornerOK z i j α β g h))))))

end DyadicCertificate.ExactBoxes.GradBoxes
end

section
namespace DyadicCertificate.ExactBoxes.GradBoxes

/-- After normalizing by 2^p the low branch benefits from the same lower
bound for the normalized mass throughout the full exponent interval. -/
theorem scaled_branch_upper {p P Q a k κ m μ : ℝ}
    (i : Bool) (ha : a ∈ Set.Icc (0:ℝ) (1/2))
    (hP : 0 ≤ P) (hPp : P ≤ p) (hpQ : p ≤ Q) (hκ : κ ≤ k) (hk : k ≤ 1/2)
    (hμ : μ ≤ 2^p*m) :
    let b := 2*(1-a-(if i then κ else 0))
    2^p * (a/(1-a)*((1-a-(if i then k else 0))^p-(if i then m else 2*m))) ≤
      a/(1-a)*(b^(if 1 ≤ b then Q else P) - (if i then μ else 2*μ)) := by
  dsimp only
  let b := 2*(1-a-(if i then κ else 0))
  have hu : 0 ≤ 1-a-(if i then k else 0) := by cases i <;> simp <;> linarith [ha.2]
  have hm : 2*(1-a-(if i then k else 0)) ≤ b := by
    cases i <;> simp [b] <;> linarith
  have b0 : 0 ≤ b := (mul_nonneg (by norm_num : (0:ℝ)≤2) hu).trans hm
  have hp' : 2^p*(1-a-(if i then k else 0))^p ≤ b^p := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ)≤2) hu]
    exact Real.rpow_le_rpow (by positivity) hm (hP.trans hPp)
  have hp'' : b^p ≤ b^(if 1 ≤ b then Q else P) := by
    split_ifs with h
    · exact Real.rpow_le_rpow_of_exponent_le h hpQ
    · exact Real.rpow_le_rpow_of_exponent_ge' b0 (le_of_not_ge h) hP hPp
  have budget : (if i then μ else 2*μ) ≤ 2^p*(if i then m else 2*m) := by
    cases i <;> simp <;> linarith
  have coeff : 0 ≤ a/(1-a) := div_nonneg ha.1 (by linarith [ha.2])
  calc
    _ = a/(1-a)*(2^p*(1-a-(if i then k else 0))^p - 2^p*(if i then m else 2*m)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub (hp'.trans hp'') budget) coeff

theorem norm_mass_sound_raw {l P : ℤ} {p m : ℝ} (pw : PowerSound)
    (hl0 : 0 ≤ l) (hlh : valR l ≤ 1/2)
    (hP : 0 ≤ P) (hp : valR P ≤ p) (half : (1/2 : ℝ)^p/2 ≤ m)
    (score : ∀ a ∈ Set.Icc (0:ℝ) (1/2), a*(1-a)^p/(1+a) ≤ m) :
    valR (max H (div (mul l (lo (2*(S-l)) P)) (S+l))) ≤ 2^p*m := by
  have l0 : 0 ≤ valR l := by simpa using (valR_le (x:=0)).mpr hl0
  have lhs : l ≤ S := valR_le.mp (by rw [valR_scale]; linarith)
  have b1 : 1 ≤ 2*(1-valR l) := by linarith
  have hpow := (pw (x:=2*(S-l)) (q:=P) (by omega) hP).1
  rw [valR_twice,valR_sub,valR_scale] at hpow
  have hp' := hpow.trans (Real.rpow_le_rpow_of_exponent_le b1 hp)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by linarith : 0 ≤ 1-valR l)] at hp'
  have hden : 0 < S+l := by linarith [scale_pos]
  have hden' : 0 < 1+valR l := by linarith
  have hw := score _ ⟨l0,hlh⟩
  have hr : 0 ≤ (2:ℝ)^p := Real.rpow_nonneg (by norm_num) _
  have half' := mul_le_mul_of_nonneg_left half hr
  have idp : (2:ℝ)^p*(1/2:ℝ)^p = 1 := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  rw [valR_max,valR_half]
  refine max_le (by nlinarith only [half',idp]) ?_
  apply (floor_div _ hden).trans
  rw [valR_add,valR_scale]
  have hh := (floor_mul l (lo (2*(S-l)) P)).trans (mul_le_mul_of_nonneg_left hp' l0)
  calc
    _ ≤ (valR l*(2^p*(1-valR l)^p))/(1+valR l) :=
      div_le_div_of_nonneg_right hh hden'.le
    _ = 2^p*(valR l*(1-valR l)^p/(1+valR l)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw hr

end DyadicCertificate.ExactBoxes.GradBoxes
end

section
namespace DyadicCertificate.ExactBoxes

noncomputable def edgeSum (P : ℝ) (u v : ℝ → ℝ) (x y : ℝ) :=
  (2*(y-x))^P + u x + v y

noncomputable def edgeSlope (P x y : ℝ) := 2*P*(2*(y-x))^(P-1)

theorem edgeSlope_bounds {A C D E x y P vl vu : ℝ} (h : 1 ≤ P) (sep : C ≤ D)
    (hx : x ∈ Set.Icc A C) (hy : y ∈ Set.Icc D E)
    (hl : vl ≤ 2*P*(2*(D-C))^(P-1)) (hu : 2*P*(2*(E-A))^(P-1) ≤ vu) :
    edgeSlope P x y ∈ Set.Icc vl vu := by
  have h₀ : 0 ≤ 2*(D-C) := by linarith
  have h₁ : 2*(D-C) ≤ 2*(y-x) := by linarith [hx.2, hy.1]
  have h₂ : 2*(y-x) ≤ 2*(E-A) := by linarith [hx.1, hy.2]
  have hp : 0 ≤ P-1 := by linarith
  have hn : 0 ≤ 2*P := by linarith
  exact ⟨hl.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h₀ h₁ hp) hn),
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h₀.trans h₁) h₂ hp) hn).trans hu⟩

theorem edgeSum_deriv_x {u v : ℝ → ℝ} {P x y du L U vl vu : ℝ} (hp : 1 ≤ P)
    (h : HasDerivAt u du x) (hb : du ∈ Set.Icc L U)
    (he : edgeSlope P x y ∈ Set.Icc vl vu) :
    HasDerivAt (fun t => edgeSum P u v t y) (du-edgeSlope P x y) x ∧
      du-edgeSlope P x y ∈ Set.Icc (L-vu) (U-vl) := by
  constructor
  · have d : HasDerivAt (fun t : ℝ => 2*(y-t)) (2*(0-1)) x :=
      ((hasDerivAt_const x y).sub (hasDerivAt_id x)).const_mul 2
    have e := (((d.rpow_const (p := P) (Or.inr hp)).add h).add_const (v y))
    exact e.congr_deriv (by dsimp [edgeSlope]; ring)
  · exact ⟨sub_le_sub hb.1 he.2, sub_le_sub hb.2 he.1⟩

theorem edgeSum_deriv_y {u v : ℝ → ℝ} {P x y dv L U vl vu : ℝ} (hp : 1 ≤ P)
    (h : HasDerivAt v dv y) (hb : dv ∈ Set.Icc L U)
    (he : edgeSlope P x y ∈ Set.Icc vl vu) :
    HasDerivAt (edgeSum P u v x) (dv+edgeSlope P x y) y ∧
      dv+edgeSlope P x y ∈ Set.Icc (L+vl) (U+vu) := by
  constructor
  · have d : HasDerivAt (fun t : ℝ => 2*(t-x)) (2*(1-0)) y :=
      ((hasDerivAt_id y).sub (hasDerivAt_const y x)).const_mul 2
    have e := (((d.rpow_const (p := P) (Or.inr hp)).add_const (u x)).add h)
    exact e.congr_deriv (by dsimp [edgeSlope]; ring)
  · exact ⟨add_le_add hb.1 he.1, add_le_add hb.2 he.2⟩

end DyadicCertificate.ExactBoxes
end

section
namespace DyadicCertificate.ExactBoxes.GradBoxes
open OMA.S_mo_385193

def ChecksPair (z : Box) (i j : Bool) (α β : ℤ) : Prop :=
  ∃ g h : Bool, cornerOK z i j α β g h = true

theorem gradient_cases {z : Box} (ok : gradient z = true) :
    (Valid z ∧ z.a.right ≤ z.b.left) ∧
      ∀ i : Bool, ∀ α ∈ exponents z.p.left z.p.right z.a i,
      ∀ j : Bool, ∀ β ∈ exponents z.p.left z.p.right z.b j, ChecksPair z i j α β := by
  unfold gradient at ok
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨ok.1, ?_⟩
  intro i α hi j β hj
  have H := List.all_eq_true.mp ok.2 i (by cases i <;> simp)
  have H := List.all_eq_true.mp H α hi
  have H := List.all_eq_true.mp H j (by cases j <;> simp)
  have H := List.all_eq_true.mp H β hj
  obtain ⟨g,_,hg⟩ := List.any_eq_true.mp H
  obtain ⟨h,_,hh⟩ := List.any_eq_true.mp hg
  exact ⟨g,h,hh⟩

@[simp] theorem valR_shift_sel (i : Bool) (k : ℤ) : valR (shift i k) = shift i (valR k) := by
  cases i <;> simp [shift]
@[simp] theorem valR_baseAt (P Q : ℤ) (i : Bool) (x : ℤ) :
    valR (baseAt P Q i x) = 2*(1-valR x-shift i (valR (params P Q).k)) := by
  simp [baseAt]

noncomputable def picked (P Q : ℤ) (i : Bool) (x : ℝ) : ℤ :=
  if 1 ≤ 2*(1-x-shift i (valR (params P Q).k)) then Q else P

theorem picked_mem {P Q : ℤ} {v : Span} {x : ℝ} (hx : v.Has x) (i : Bool) :
    picked P Q i x ∈ exponents P Q v i := by
  change valR v.left ≤ x ∧ x ≤ valR v.right at hx
  have hr := hx.2; have hl := hx.1
  unfold exponents
  split_ifs with h h'
  · have h := valR_le.mpr h
    simp only [valR_scale,valR_baseAt] at h
    simp [picked,show 1 ≤ 2*(1-x-shift i (valR (params P Q).k)) by linarith]
  · have h' := valR_lt.mpr h'
    simp only [valR_scale,valR_baseAt] at h'
    simp [picked,show ¬ 1 ≤ 2*(1-x-shift i (valR (params P Q).k)) by linarith]
  · unfold picked; split_ifs <;> simp

private theorem scaled_single {P Q : ℤ} {v : Span} {x p m k : ℝ} (hx : v.Has x)
    (hi : x ∈ Set.Icc (0:ℝ) (1/2)) (hP : 0 ≤ valR P) (hp : valR P ≤ p) (hq : p ≤ valR Q)
    (hk : valR (params P Q).k ≤ k) (hk' : k ≤ 1/2) (hm : valR (normMass P Q) ≤ 2^p*m) :
    ∃ i : Bool, ∃ α ∈ exponents P Q v i,
      2^p * scalarB p m k x ≤ bfun (valR α) (valR (normMass P Q)) (valR (params P Q).k) i x := by
  have hb (i : Bool) := scaled_branch_upper i hi hP hp hq hk hk' hm
  rw [scalarB_eq_branches hi]
  rcases le_total (x/(1-x)*((1-x)^p-2*m)) (x/(1-x)*((1-x-k)^p-m)) with h|h
  · rw [max_eq_right h]
    refine ⟨true,picked P Q true x,picked_mem hx true,?_⟩
    simpa [bfun,picked,shift,charge,apply_ite valR] using hb true
  · rw [max_eq_left h]
    refine ⟨false,picked P Q false x,picked_mem hx false,?_⟩
    simpa [bfun,picked,shift,charge,apply_ite valR] using hb false

/-- The normalized edge inequalities for the finitely enumerated branches
    suffice for the original unscaled high/high cost. -/
theorem gradient_reduce {z : Box} {p a b m k : ℝ} (hc : LeafContext z p a b m k)
    (hab : a ≤ b) (hm : valR (normMass z.p.left z.p.right) ≤ 2^p*m)
    (hedge : ∀ i : Bool, ∀ α ∈ exponents z.p.left z.p.right z.a i,
      ∀ j : Bool, ∀ β ∈ exponents z.p.left z.p.right z.b j,
      let μ := valR (normMass z.p.left z.p.right)
      let κ := valR (params z.p.left z.p.right).k
      edgeSum (valR z.p.left) (bfun (valR α) μ κ i) (bfun (valR β) μ κ j) a b ≤ 2*μ) :
    |a-b|^p + scalarB p m k a + scalarB p m k b ≤ 2*m := by
  have hp₂ : 2 ≤ valR z.p.left := by simpa using valR_le.mpr hc.pmin
  have hp₀ : 0 ≤ valR z.p.left := by linarith
  have unit {v : Span} {x : ℝ} (h : v.Has x) (h₀ : 0 ≤ v.left) (h₁ : v.right ≤ H) :
      x ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨(by simpa using (valR_le (x:=0)).mpr h₀ : 0 ≤ valR v.left).trans h.1,
       (show x ≤ valR v.right from h.2).trans (by simpa using valR_le.mpr h₁)⟩
  have ha := unit hc.inside.2.1 hc.aMin hc.aMax
  have hb := unit hc.inside.2.2 hc.bMin hc.bMax
  obtain ⟨i,α,hi,hA⟩ := scaled_single hc.inside.2.1 ha hp₀ hc.inside.1.1 hc.inside.1.2 hc.hk hc.kMax hm
  obtain ⟨j,β,hj,hB⟩ := scaled_single hc.inside.2.2 hb hp₀ hc.inside.1.1 hc.inside.1.2 hc.hk hc.kMax hm
  have h := hedge i α hi j β hj
  dsimp only [edgeSum] at h
  have hd : 0 ≤ 2*(b-a) := by linarith
  have he := Real.rpow_le_rpow_of_exponent_ge' hd (by linarith [ha.1,hb.2]) hp₀ hc.inside.1.1
  rw [Real.mul_rpow (by norm_num) (sub_nonneg.mpr hab)] at he
  rw [abs_of_nonpos (sub_nonpos.mpr hab),neg_sub]
  apply le_of_mul_le_mul_left (a:=(2:ℝ)^p) _ (Real.rpow_pos_of_pos (by norm_num) _)
  linarith only [hA,hB,he,h,hm]

end DyadicCertificate.ExactBoxes.GradBoxes
end

section
namespace DyadicCertificate.ExactBoxes.Gradient

noncomputable def branch (α s c x : ℝ) := x/(1-x)*((2*(1-x-s))^α-c)
noncomputable def slope (α s c x : ℝ) :=
  ((2*(1-x-s))^α-c)/(1-x)^2 - (x/(1-x))*(2*α*(2*(1-x-s))^(α-1))

theorem derivative {α s c x : ℝ} (hα : 1 ≤ α) (hx : x < 1) :
    HasDerivAt (branch α s c) (slope α s c x) x := by
  have h1 : (1:ℝ)-x ≠ 0 := by linarith
  have hId : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have hsub := hId.const_sub 1
  have hbase := ((hsub.sub_const s).const_mul 2).rpow_const (p:=α) (Or.inr hα)
  have d := (hId.div hsub h1).mul (hbase.sub_const c)
  apply d.congr_deriv
  dsimp [slope]
  field_simp [h1]
  ring

private theorem nonnegV {x : ℤ} (hx : 0 ≤ x) : 0 ≤ valR x := by
  simpa using (valR_le (x:=0)).mpr hx

private theorem roundLo (z d : ℤ) (hd : 0 < d) :
    valR (z*S*S / d^2) ≤ valR z/(valR d)^2 := by
  have h := (scaled_bounds (z*S*S) (sq_pos_of_pos hd) scale_pos).1
  apply h.trans
  apply le_of_eq
  unfold valR
  push_cast
  have hs : (S:ℝ) ≠ 0 := by exact_mod_cast scale_pos.ne'
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

private theorem roundHi (z d : ℤ) (hd : 0 < d) :
    valR z/(valR d)^2 ≤ valR (ceilQuot (z*S*S) (d^2)) := by
  have h := (scaled_bounds (z*S*S) (sq_pos_of_pos hd) scale_pos).2
  apply le_trans _ h
  apply le_of_eq
  unfold valR
  push_cast
  have hs : (S:ℝ) ≠ 0 := by exact_mod_cast scale_pos.ne'
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

/-- Directed quotient bounds for the term with denominator (1-x)^2. -/
theorem signed_quotient {v : Span} {x Z : ℝ} {zl zh : ℤ}
    (hx : v.Has x) (hr : v.right < S)
    (hl : valR zl ≤ Z) (hu : Z ≤ valR zh) :
    valR (zl*S*S / (S-(if 0 ≤ zl then v.left else v.right))^2) ≤ Z/(1-x)^2 ∧
    Z/(1-x)^2 ≤ valR (ceilQuot (zh*S*S) ((S-(if 0 ≤ zh then v.right else v.left))^2)) := by
  change valR v.left ≤ x ∧ x ≤ valR v.right at hx
  have hR : valR v.right < 1 := by simpa using valR_lt.mpr hr
  have hL : v.left < S := (valR_le.mp (hx.1.trans hx.2)).trans_lt hr
  have ld : 0 < 1-valR v.left := by linarith [hx.1,hx.2]
  have rd : 0 < 1-valR v.right := by linarith
  have xd : 0 < 1-x := by linarith [hx.2]
  have leL : (1-x)^2 ≤ (1-valR v.left)^2 :=
    pow_le_pow_left₀ xd.le (by linarith [hx.1]) 2
  have leR : (1-valR v.right)^2 ≤ (1-x)^2 :=
    pow_le_pow_left₀ rd.le (by linarith [hx.2]) 2
  constructor
  · split_ifs with h
    · have hh := roundLo zl (S-v.left) (sub_pos.mpr hL)
      simp only [valR_sub,valR_scale] at hh
      exact hh.trans (div_le_div₀ ((nonnegV h).trans hl) hl (sq_pos_of_pos xd) leL)
    · have hh := roundLo zl (S-v.right) (sub_pos.mpr hr)
      simp only [valR_sub,valR_scale] at hh
      have hn : valR zl ≤ 0 := by simpa using (valR_le (y:=0)).mpr (le_of_not_ge h)
      apply hh.trans
      apply (div_le_div_iff₀ (sq_pos_of_pos rd) (sq_pos_of_pos xd)).mpr
      exact (mul_le_mul_of_nonpos_left leR hn).trans
        (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
  · split_ifs with h
    · have hh := roundHi zh (S-v.right) (sub_pos.mpr hr)
      simp only [valR_sub,valR_scale] at hh
      exact (div_le_div₀ (nonnegV h) hu (sq_pos_of_pos rd) leR).trans hh
    · have hh := roundHi zh (S-v.left) (sub_pos.mpr hL)
      simp only [valR_sub,valR_scale] at hh
      have hn : valR zh ≤ 0 := by simpa using (valR_le (y:=0)).mpr (le_of_not_ge h)
      apply le_trans _ hh
      apply (div_le_div_iff₀ (sq_pos_of_pos xd) (sq_pos_of_pos ld)).mpr
      exact (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans (mul_le_mul_of_nonpos_left leL hn)


def intBounds (a s c : ℤ) (v : Span) : ℤ × ℤ :=
  let l := 2*(S-v.right-s)
  let h := 2*(S-v.left-s)
  let zl := lo l a - c
  let zh := hi h a - c
  let L := zl*S*S / (S-(if 0 ≤ zl then v.left else v.right))^2
  let U := ceilQuot (zh*S*S) ((S-(if 0 ≤ zh then v.right else v.left))^2)
  (L-mulu (divu v.right (S-v.right)) (mulu (2*a) (hi h (a-S))),
   U-mul (div v.left (S-v.left)) (mul (2*a) (lo l (a-S))))

theorem intBounds_sound (pw : PowerSound) {a s c : ℤ} {v : Span} {x : ℝ}
    (ha : S ≤ a) (hl : 0 ≤ v.left) (hr : v.right < S)
    (hshift : 0 ≤ S-v.right-s) (hx : v.Has x) :
    valR (intBounds a s c v).1 ≤ slope (valR a) (valR s) (valR c) x ∧
      slope (valR a) (valR s) (valR c) x ≤ valR (intBounds a s c v).2 := by
  change valR v.left ≤ x ∧ x ≤ valR v.right at hx
  have hv := valR_le.mp (hx.1.trans hx.2)
  have hR : valR v.right < 1 := by simpa using valR_lt.mpr hr
  have hL := hv.trans_lt hr
  have hx0 := (nonnegV hl).trans hx.1
  have hx1 := hx.2.trans_lt hR
  have ha0 := scale_pos.le.trans ha
  have hs0 := nonnegV hshift
  simp only [valR_sub,valR_scale] at hs0
  let t := 2*(1-x-valR s)
  have ht : 0 ≤ t := by dsimp [t]; linarith [hx.2]
  let l := 2*(S-v.right-s)
  let H' := 2*(S-v.left-s)
  have ll : 0 ≤ l := by dsimp only [l]; omega
  have lH : l ≤ H' := by dsimp only [l,H']; omega
  have lt' : valR l ≤ t := by simp only [l,valR_twice,valR_sub,valR_scale,t]; linarith [hx.2]
  have tH : t ≤ valR H' := by simp only [H',valR_twice,valR_sub,valR_scale,t]; linarith [hx.1]
  have powb (e : ℤ) (he : 0 ≤ e) :
      valR (lo l e) ≤ t^(valR e) ∧ t^(valR e) ≤ valR (hi H' e) :=
    ⟨(pw ll he).1.trans (Real.rpow_le_rpow (nonnegV ll) lt' (nonnegV he)),
      (Real.rpow_le_rpow ht tH (nonnegV he)).trans (pw (ll.trans lH) he).2⟩
  obtain ⟨plo,phi⟩ := powb a ha0
  obtain ⟨dlo,dhi⟩ := powb (a-S) (sub_nonneg.mpr ha)
  simp only [valR_sub,valR_scale] at dlo dhi
  let zl := lo l a - c
  let zh := hi H' a - c
  have zl' : valR zl ≤ t^(valR a)-valR c := by simp only [zl,valR_sub]; linarith
  have zh' : t^(valR a)-valR c ≤ valR zh := by simp only [zh,valR_sub]; linarith
  obtain ⟨ql,qh⟩ := signed_quotient (Z:=t^(valR a)-valR c) hx hr zl' zh'
  have roLo := (floor_div v.left (sub_pos.mpr hL))
  have roHi := (ceil_div v.right (sub_pos.mpr hr))
  simp only [valR_sub,valR_scale] at roLo roHi
  have rrL := roLo.trans (odds_mono hx.1 hx1)
  have rrH := (odds_mono hx.2 hR).trans roHi
  have rrL0 : 0 ≤ div v.left (S-v.left) :=
    Int.ediv_nonneg (mul_nonneg hl scale_pos.le) (sub_nonneg.mpr hL.le)
  have rr0 : 0 ≤ x/(1-x) := div_nonneg hx0 (sub_nonneg.mpr hx1.le)
  have ha2 : 0 ≤ 2*valR a := mul_nonneg zero_le_two (nonnegV ha0)
  have sl0 := mul_nonneg ha2 (Real.rpow_nonneg ht (valR a-1))
  have slL : valR (mul (2*a) (lo l (a-S))) ≤ 2*valR a*t^(valR a-1) := by
    apply (floor_mul _ _).trans
    rw [valR_twice]
    exact mul_le_mul_of_nonneg_left dlo ha2
  have slU : 2*valR a*t^(valR a-1) ≤ valR (mulu (2*a) (hi H' (a-S))) := by
    apply le_trans _ (mul_bounds (2*a) (hi H' (a-S)) scale_pos).2
    change _ ≤ valR (2*a) * valR (hi H' (a-S))
    rw [valR_twice]
    exact mul_le_mul_of_nonneg_left dhi ha2
  have prodL := (floor_mul (div v.left (S-v.left)) (mul (2*a) (lo l (a-S)))).trans
    ((mul_le_mul_of_nonneg_left slL (nonnegV rrL0)).trans (mul_le_mul_of_nonneg_right rrL sl0))
  have prodH := ((mul_le_mul_of_nonneg_left slU rr0).trans
    (mul_le_mul_of_nonneg_right rrH (sl0.trans slU))).trans
    (mul_bounds (divu v.right (S-v.right)) (mulu (2*a) (hi H' (a-S))) scale_pos).2
  change valR _ ≤ (t^(valR a)-valR c)/(1-x)^2-x/(1-x)*(2*valR a*t^(valR a-1)) ∧
    (t^(valR a)-valR c)/(1-x)^2-x/(1-x)*(2*valR a*t^(valR a-1)) ≤ valR _
  constructor
  · change valR (_ - _) ≤ _
    rw [valR_sub]
    exact sub_le_sub ql prodH
  · change _ ≤ valR (_ - _)
    rw [valR_sub]
    exact sub_le_sub qh prodL

end DyadicCertificate.ExactBoxes.Gradient
end

section
namespace DyadicCertificate.ExactBoxes.GradBoxes

noncomputable def bSlope (α μ κ : ℝ) (i : Bool) (x : ℝ) :=
  Gradient.slope α (shift i κ) (charge i μ) x

@[simp] theorem valR_shift (i : Bool) (k : ℤ) :
    valR (shift i k) = shift i (valR k) := by cases i <;> simp [shift]
@[simp] theorem valR_charge (i : Bool) (m : ℤ) :
    valR (charge i m) = charge i (valR m) := by cases i <;> simp [charge]

theorem derivBounds_sound (pw : PowerSound) {P Q α : ℤ} {v : Span} {x : ℝ}
    (i : Bool) (hα : S ≤ α) (hF : 0 ≤ v.left) (hG : v.right ≤ H)
    (hk : (params P Q).k ≤ H) (hx : v.Has x) :
    let μ := valR (normMass P Q)
    let κ := valR (params P Q).k
    let D := bSlope (valR α) μ κ i x
    HasDerivAt (bfun (valR α) μ κ i) D x ∧
      valR (derivBounds P Q v i α).1 ≤ D ∧ D ≤ valR (derivBounds P Q v i α).2 := by
  have hH : H < S := by norm_num [H,S]
  have hHS : 2*H=S := by norm_num [H,S]
  have hshift : 0 ≤ S-v.right-shift i (params P Q).k := by
    cases i <;> simp only [shift, Bool.false_eq_true, if_false, if_true] <;> omega
  have h := Gradient.intBounds_sound (c:=charge i (normMass P Q)) pw hα hF
    (hG.trans_lt hH) hshift hx
  have hr : valR v.right < 1 := by simpa using valR_lt.mpr (hG.trans_lt hH)
  refine ⟨Gradient.derivative (by simpa using valR_le.mpr hα) (hx.2.trans_lt hr), ?_⟩
  have eq : Gradient.intBounds α (shift i (params P Q).k) (charge i (normMass P Q)) v =
      derivBounds P Q v i α := by
    simp only [Gradient.intBounds,derivBounds,baseAt,sq]
    rfl
  rw [eq,valR_shift,valR_charge] at h
  exact h

end DyadicCertificate.ExactBoxes.GradBoxes
end

section
namespace DyadicCertificate.ExactBoxes.GradBoxes

theorem costSlope_sound {z : Box} (hv : Valid z) (sep : z.a.right ≤ z.b.left)
    {x y : ℝ} (hx : z.a.Has x) (hy : z.b.Has y) :
    edgeSlope (valR z.p.left) x y ∈ Set.Icc (valR (costSlope z).1) (valR (costSlope z).2) := by
  let P := z.p.left
  have hP : 2*S ≤ P := hv.1
  have p₂ : 2 ≤ valR P := by simpa using valR_le.mpr hP
  have pos := scale_pos
  have pn : 0 ≤ P-S := by omega
  have d₀ : 0 ≤ 2*(z.b.left-z.a.right) := by omega
  have d₁ : 0 ≤ 2*(z.b.right-z.a.left) := by
    have ha := hv.2.2.2.2.1
    have hb := hv.2.2.2.2.2.2.2.1
    omega
  have hs : 0 ≤ 2*valR P := by linarith
  apply edgeSlope_bounds (by linarith : 1 ≤ valR P) (valR_le.mpr sep) hx hy
  · have l := lo_sound d₀ pn
    change valR (lo _ _) ≤ (valR _)^(valR _) at l
    simp only [valR_twice,valR_sub,valR_scale] at l
    exact (floor_mul _ _).trans (by rw [valR_twice]; exact mul_le_mul_of_nonneg_left l hs)
  · have u := hi_sound d₁ pn
    change (valR _)^(valR _) ≤ valR (hi _ _) at u
    simp only [valR_twice,valR_sub,valR_scale] at u
    have up := (DyadicCertificate.mul_bounds (2*P)
      (hi (2*(z.b.right-z.a.left)) (P-S)) scale_pos).2
    change valR (2*P) * valR (hi _ _) ≤ valR (mulu _ _) at up
    rw [valR_twice] at up
    exact (mul_le_mul_of_nonneg_left u hs).trans up

end DyadicCertificate.ExactBoxes.GradBoxes
end

section
namespace DyadicCertificate.ExactBoxes

private theorem interval_increment {f df : ℝ → ℝ} {A C x y L U : ℝ}
    (hx : x ∈ Set.Icc A C) (hy : y ∈ Set.Icc A C) (hxy : x ≤ y)
    (hd : ∀ t ∈ Set.Icc A C, HasDerivAt f (df t) t ∧ df t ∈ Set.Icc L U) :
    f y - f x ≤ (C-A)*max 0 U ∧ f x - f y ≤ (C-A)*max 0 (-L) := by
  have width : 0 ≤ C-A := sub_nonneg.mpr (hx.1.trans hx.2)
  rcases eq_or_lt_of_le hxy with rfl | hxy
  · simpa only [sub_self] using
      And.intro (mul_nonneg width (le_max_left 0 U)) (mul_nonneg width (le_max_left 0 (-L)))
  have subset : Set.Icc x y ⊆ Set.Icc A C :=
    fun _ ht => ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f df hxy
    (fun v hv => (hd v (subset hv)).1.continuousAt.continuousWithinAt)
    (fun v hv => (hd v (subset (Set.Ioo_subset_Icc_self hv))).1)
  have ht' := (hd t (subset (Set.Ioo_subset_Icc_self ht))).2
  have hc := (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he
  have gap : y-x ≤ C-A := sub_le_sub hy.2 hx.1
  constructor
  · calc
      f y-f x = (y-x)*df t := by linarith only [hc, mul_comm (df t) (y-x)]
      _ ≤ (y-x)*max 0 U := mul_le_mul_of_nonneg_left
        (ht'.2.trans (le_max_right 0 U)) (sub_nonneg.mpr hxy.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right gap (le_max_left 0 U)
  · calc
      f x-f y = (y-x)*(-df t) := by linarith only [hc, mul_comm (df t) (y-x), mul_neg (y-x) (df t)]
      _ ≤ (y-x)*max 0 (-L) := mul_le_mul_of_nonneg_left
        ((neg_le_neg ht'.1).trans (le_max_right 0 (-L))) (sub_nonneg.mpr hxy.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right gap (le_max_left 0 (-L))

theorem interval_corner_bound {f df : ℝ → ℝ} {A C x L U : ℝ} (right : Bool)
    (hx : x ∈ Set.Icc A C)
    (hd : ∀ t ∈ Set.Icc A C, HasDerivAt f (df t) t ∧ df t ∈ Set.Icc L U) :
    f x ≤ f (if right then C else A) + (C-A)*(if right then max 0 (-L) else max 0 U) := by
  have hac := hx.1.trans hx.2
  cases right
  · have h := (interval_increment (Set.left_mem_Icc.mpr hac) hx hx.1 hd).1
    simpa using (sub_le_iff_le_add'.mp h)
  · have h := (interval_increment hx (Set.right_mem_Icc.mpr hac) hx.2 hd).2
    simpa using (sub_le_iff_le_add'.mp h)

/-- Independent directional derivative enclosures majorize the function on
a rectangle by a corner value and the two signed width corrections. -/
theorem rectangle_corner_bound {F fx fy : ℝ → ℝ → ℝ} {A C D E a b al ah bl bh cap : ℝ}
    (g h : Bool) (ha : a ∈ Set.Icc A C) (hb : b ∈ Set.Icc D E)
    (hdx : ∀ x ∈ Set.Icc A C, ∀ y ∈ Set.Icc D E,
      HasDerivAt (fun t => F t y) (fx x y) x ∧ fx x y ∈ Set.Icc al ah)
    (hdy : ∀ x ∈ Set.Icc A C, ∀ y ∈ Set.Icc D E,
      HasDerivAt (F x) (fy x y) y ∧ fy x y ∈ Set.Icc bl bh)
    (hcap : F (if g then C else A) (if h then E else D) +
      (C-A)*(if g then max 0 (-al) else max 0 ah) +
      (E-D)*(if h then max 0 (-bl) else max 0 bh) ≤ cap) :
    F a b ≤ cap := by
  let c := if g then C else A
  have hc : c ∈ Set.Icc A C := by
    cases g
    · exact Set.left_mem_Icc.mpr (ha.1.trans ha.2)
    · exact Set.right_mem_Icc.mpr (ha.1.trans ha.2)
  have hx := interval_corner_bound g ha (fun t ht => hdx t ht b hb)
  have hy := interval_corner_bound h hb (hdy c hc)
  change F a b ≤ F c b + _ at hx
  change F c (if h then E else D) + _ + _ ≤ cap at hcap
  linarith only [hx,hy,hcap]

end DyadicCertificate.ExactBoxes
end

section
namespace DyadicCertificate.ExactBoxes.GradBoxes

private theorem vneg (z : ℤ) : valR (-z) = - valR z := by simp [valR, neg_div]

/-- Upper enclosure for the normalized branch score at an integer endpoint.
The subtracted quantity c can have either sign. -/
theorem point_round_raw (pw : PowerSound) {z s c α : ℤ}
    (hz : 0 ≤ z) (hZ : z < S) (hbase : 0 ≤ 2*(S-z-s)) (hα : 0 ≤ α) :
    valR z / (1-valR z) * ((2*(1-valR z-valR s))^(valR α)-valR c) ≤
      valR (ceilQuot (z*(hi (2*(S-z-s)) α - c)) (S-z)) := by
  have hs : (0:ℝ) < (S:ℤ) := by exact_mod_cast scale_pos
  have hzr : 0 ≤ valR z := by simpa using (valR_le (x:=0)).mpr hz
  have hZr : valR z < 1 := by simpa using valR_lt.mpr hZ
  have hp := (pw hbase hα).2
  simp only [valR_twice,valR_sub,valR_scale] at hp
  let t := hi (2*(S-z-s)) α - c
  have ht : (2*(1-valR z-valR s))^(valR α)-valR c ≤ valR t := by
    simpa only [t,valR_sub] using sub_le_sub_right hp (valR c)
  have hround := (scaled_bounds (z*t) (sub_pos.mpr hZ) scale_pos).2
  calc
    _ ≤ valR z/(1-valR z)*valR t :=
      mul_le_mul_of_nonneg_left ht (div_nonneg hzr (sub_nonneg.mpr hZr.le))
    _ = ((((z*t : ℤ):ℝ)/((S-z:ℤ):ℝ))/(S:ℝ)) := by
      unfold valR
      push_cast
      field_simp [hs.ne',show (S:ℝ)-(z:ℝ) ≠ 0 by exact_mod_cast sub_ne_zero_of_ne hZ.ne']
    _ ≤ _ := hround

/-- One directed product is a valid enclosure for the chosen corner's
one-dimensional mean-value correction. -/
theorem width_budget (g : Bool) (A C L U : ℤ) :
    (valR C-valR A)*(if g then max 0 (-valR L) else max 0 (valR U)) ≤
      valR (mulu (C-A) (max 0 (if g then -L else U))) := by
  have h := (mul_bounds (C-A) (max 0 (if g then -L else U)) scale_pos).2
  change valR (C-A)*valR (max 0 (if g then -L else U)) ≤ valR (mulu (C-A) (max 0 (if g then -L else U))) at h
  cases g <;> simpa only [Bool.false_eq_true, if_false, if_true, valR_sub,
    valR_max,valR_zero,vneg] using h

/-- Decode the single successful corner inequality. The five summands in
the classifier are the edge cost, two branch scores, and two width corrections. -/
theorem corner_cap_raw (g h : Bool) {A C D E al ah bl bh d pa pb m : ℤ} {v : ℝ}
    (hv : v ≤ valR d + valR pa + valR pb)
    (htest : d+pa+pb+mulu (C-A) (max 0 (if g then -al else ah)) +
      mulu (E-D) (max 0 (if h then -bl else bh)) ≤ 2*m) :
    v + (valR C-valR A)*(if g then max 0 (-valR al) else max 0 (valR ah))
      + (valR E-valR D)*(if h then max 0 (-valR bl) else max 0 (valR bh)) ≤ 2*valR m := by
  have bound := valR_le.mpr htest
  simp only [valR_add,valR_twice] at bound
  exact (add_le_add (add_le_add hv (width_budget g A C al ah)) (width_budget h D E bl bh)).trans bound

theorem pointBound_sound (pw : PowerSound) {P Q z α : ℤ} (i : Bool)
    (hα : 0 ≤ α) (hz : 0 ≤ z) (hz' : z ≤ H) (hk : valR (params P Q).k ≤ 1/2) :
    bfun (valR α) (valR (normMass P Q)) (valR (params P Q).k) i (valR z) ≤
      valR (pointBound P Q z i α) := by
  have hS : z < S := hz'.trans_lt (by norm_num [H,S])
  have hk' : (params P Q).k ≤ H := valR_le.mp (by simpa only [valR_half] using hk)
  have hHS : 2*H=S := by norm_num [H,S]
  have hb : 0 ≤ 2*(S-z-shift i (params P Q).k) := by
    cases i <;> simp only [shift,Bool.false_eq_true,if_false,if_true] <;> omega
  have h := point_round_raw (z:=z) (s:=shift i (params P Q).k)
    (c:=charge i (normMass P Q)) pw hz hS hb hα
  cases i <;> simpa only [pointBound,baseAt,bfun,charge,shift,Bool.false_eq_true,if_false,
    if_true,valR_twice,valR_zero] using h

theorem endAt_bounds (v : Span) (g : Bool) (hlr : v.left ≤ v.right) :
    v.left ≤ endAt v g ∧ endAt v g ≤ v.right := by cases g <;> simp [endAt,hlr]

/-- Soundness of a specific accepted corner of the normalized gradient box. -/
theorem cornerOK_sound (pw : PowerSound) {z : Box} {i j : Bool} {α β : ℤ} {g h : Bool}
    (hz : Valid z) (hsep : z.a.right ≤ z.b.left) (hk : valR (params z.p.left z.p.right).k ≤ 1/2)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (ok : cornerOK z i j α β g h = true) :
    let P := z.p.left
    let Q := z.p.right
    let x := valR (endAt z.a g)
    let y := valR (endAt z.b h)
    let μ := valR (normMass P Q)
    let κ := valR (params P Q).k
    (2*(y-x))^(valR P) + bfun (valR α) μ κ i x + bfun (valR β) μ κ j y +
      (valR z.a.right-valR z.a.left)*(if g then max 0 (-valR (slopeA z i α).1) else max 0 (valR (slopeA z i α).2)) +
      (valR z.b.right-valR z.b.left)*(if h then max 0 (-valR (slopeB z j β).1) else max 0 (valR (slopeB z j β).2)) ≤ 2*μ := by
  dsimp only
  obtain ⟨hP,_,_,ha,ha',haH,hb,hb',hbH⟩ := hz
  have xa := endAt_bounds z.a g ha'
  have yb := endAt_bounds z.b h hb'
  have hP' : 0 ≤ z.p.left := by linarith [scale_pos]
  have hgap := (pw (show 0 ≤ 2*(endAt z.b h-endAt z.a g) by omega) hP').2
  rw [valR_twice,valR_sub] at hgap
  have h₁ := pointBound_sound pw i hα (ha.trans xa.1) (xa.2.trans haH) hk
  have h₂ := pointBound_sound pw j hβ (hb.trans yb.1) (yb.2.trans hbH) hk
  apply corner_cap_raw g h (add_le_add (add_le_add hgap h₁) h₂)
  exact of_decide_eq_true ok

end DyadicCertificate.ExactBoxes.GradBoxes
end

section
namespace DyadicCertificate.ExactBoxes.GradBoxes
open OMA.S_mo_385193

private theorem exponent_ge {P Q α : ℤ} {v : Span} {i : Bool}
    (hP : S ≤ P) (hQ : P ≤ Q) (he : α ∈ exponents P Q v i) : S ≤ α := by
  unfold exponents at he
  split_ifs at he <;> simp at he <;> omega

theorem gradient_integer_leaf {z : Box} {p a b m k : ℝ} (hc : LeafContext z p a b m k)
    (hm : valR (normMass z.p.left z.p.right) ≤ 2^p*m)
    (ok : gradient z = true) :
    |a-b|^p + scalarB p m k a + scalarB p m k b ≤ 2*m := by
  obtain ⟨⟨hv,sep⟩,pairs⟩ := gradient_cases ok
  have hP := hv.1
  have hQ := hv.2.1
  have p₂ : 2 ≤ valR z.p.left := by simpa using valR_le.mpr hP
  have p₁ : S ≤ z.p.left := by have := scale_pos; omega
  have hab := hc.inside.2.1.2.trans ((valR_le.mpr sep).trans hc.inside.2.2.1)
  have hk := hc.hk.trans hc.kMax
  have hkm : (params z.p.left z.p.right).k ≤ H := valR_le.mp (by simpa using hk)
  apply gradient_reduce hc hab hm
  intro i α hi j β hj
  dsimp only
  obtain ⟨g,h,corner⟩ := pairs i α hi j β hj
  have halpha := exponent_ge p₁ hQ hi
  have hbeta := exponent_ge p₁ hQ hj
  let P := z.p.left
  let Q := z.p.right
  let μ := valR (normMass P Q)
  let κ := valR (params P Q).k
  apply rectangle_corner_bound
    (F:=edgeSum (valR P) (bfun (valR α) μ κ i) (bfun (valR β) μ κ j))
    (fx:=fun x y => bSlope (valR α) μ κ i x - edgeSlope (valR P) x y)
    (fy:=fun x y => bSlope (valR β) μ κ j y + edgeSlope (valR P) x y)
    (al:=valR (slopeA z i α).1) (ah:=valR (slopeA z i α).2)
    (bl:=valR (slopeB z j β).1) (bh:=valR (slopeB z j β).2)
    (A:=valR z.a.left) (C:=valR z.a.right) (D:=valR z.b.left) (E:=valR z.b.right)
    g h hc.inside.2.1 hc.inside.2.2
  · intro x hx y hy
    have u := derivBounds_sound checker_power_sound (P:=P) (Q:=Q) i halpha hc.aMin hc.aMax hkm hx
    have s := costSlope_sound hv sep hx hy
    have hd := edgeSum_deriv_x (v:=bfun (valR β) μ κ j) (by linarith : 1 ≤ valR z.p.left) u.1 u.2 s
    simpa only [slopeA,valR_sub] using hd
  · intro x hx y hy
    have u := derivBounds_sound checker_power_sound (P:=P) (Q:=Q) j hbeta hc.bMin hc.bMax hkm hy
    have s := costSlope_sound hv sep hx hy
    have hd := edgeSum_deriv_y (u:=bfun (valR α) μ κ i) (by linarith : 1 ≤ valR z.p.left) u.1 u.2 s
    simpa only [slopeB,valR_add] using hd
  · have hs : 0 ≤ S := scale_pos.le
    have c := cornerOK_sound checker_power_sound hv sep hk (hs.trans halpha) (hs.trans hbeta) corner
    simpa only [edgeSum,endAt,apply_ite valR] using c

end DyadicCertificate.ExactBoxes.GradBoxes
end

section
namespace DyadicCertificate.ExactBoxes

/-- Every real point in the parent is in an accepted finite box. -/
def AcceptedCover (z : Box) : Prop :=
  ∀ p a b, z.Has p a b → ∃ w : Box, (classify w).isSome = true ∧ w.Has p a b

theorem cover_leaf {z : Box} (h : (classify z).isSome = true) : AcceptedCover z :=
  fun _ _ _ hp => ⟨z,h,hp⟩

inductive Axis where | p | a | b

def face (i : Axis) (t : ℤ) (z : Box) : Box × Box :=
  match i with
  | .p => (⟨⟨z.p.left,t⟩,z.a,z.b⟩, ⟨⟨t,z.p.right⟩,z.a,z.b⟩)
  | .a => (⟨z.p,⟨z.a.left,t⟩,z.b⟩, ⟨z.p,⟨t,z.a.right⟩,z.b⟩)
  | .b => (⟨z.p,z.a,⟨z.b.left,t⟩⟩, ⟨z.p,z.a,⟨t,z.b.right⟩⟩)

private theorem span_face (v : Span) (t : ℤ) {x : ℝ} (hx : v.Has x) :
    (Span.mk v.left t).Has x ∨ (Span.mk t v.right).Has x := by
  rcases le_total x ((t : ℝ)/S) with h | h
  · exact Or.inl ⟨hx.1,h⟩
  · exact Or.inr ⟨h,hx.2⟩

theorem cover_face (i : Axis) (t : ℤ) {z : Box}
    (hl : AcceptedCover (face i t z).1) (hr : AcceptedCover (face i t z).2) :
    AcceptedCover z := by
  intro p a b h
  cases i with
  | p =>
    rcases span_face _ t h.1 with h'|h'
    · exact hl _ _ _ ⟨h',h.2⟩
    · exact hr _ _ _ ⟨h',h.2⟩
  | a =>
    rcases span_face _ t h.2.1 with h'|h'
    · exact hl _ _ _ ⟨h.1,h',h.2.2⟩
    · exact hr _ _ _ ⟨h.1,h',h.2.2⟩
  | b =>
    rcases span_face _ t h.2.2 with h'|h'
    · exact hl _ _ _ ⟨h.1,h.2.1,h'⟩
    · exact hr _ _ _ ⟨h.1,h.2.1,h'⟩

theorem AcceptedCover.apply {z : Box} (h : AcceptedCover z)
    {goal : ℝ → ℝ → ℝ → Prop}
    (leaf : ∀ w : Box, (classify w).isSome = true → ∀ p a b, w.Has p a b → goal p a b)
    (p a b : ℝ) (inside : z.Has p a b) : goal p a b := by
  obtain ⟨w, hw, hx⟩ := h _ _ _ inside
  exact leaf w hw _ _ _ hx

end DyadicCertificate.ExactBoxes
end

section
namespace DyadicCertificate.ExactBoxes

def CoverBy (accept : Box → Prop) (z : Box) : Prop :=
  ∀ p a b, z.Has p a b → ∃ w : Box, accept w ∧ w.Has p a b

theorem CoverBy.leaf {accept : Box → Prop} {z : Box} (h : accept z) : CoverBy accept z :=
  fun _ _ _ hz => ⟨z,h,hz⟩

private theorem any_span_cut (s : Span) (t : ℤ) {x : ℝ} (h : s.Has x) :
    (Span.mk s.left t).Has x ∨ (Span.mk t s.right).Has x := by
  rcases le_total x ((t:ℝ)/S) with h' | h'
  · exact Or.inl ⟨h.1,h'⟩
  · exact Or.inr ⟨h',h.2⟩

theorem CoverBy.cut {accept : Box → Prop} (i : Axis) (t : ℤ) {z : Box}
    (hl : CoverBy accept (face i t z).1) (hr : CoverBy accept (face i t z).2) :
    CoverBy accept z := by
  intro p a b h
  cases i with
  | p =>
    rcases any_span_cut _ t h.1 with h'|h'
    · exact hl _ _ _ ⟨h',h.2⟩
    · exact hr _ _ _ ⟨h',h.2⟩
  | a =>
    rcases any_span_cut _ t h.2.1 with h'|h'
    · exact hl _ _ _ ⟨h.1,h',h.2.2⟩
    · exact hr _ _ _ ⟨h.1,h',h.2.2⟩
  | b =>
    rcases any_span_cut _ t h.2.2 with h'|h'
    · exact hl _ _ _ ⟨h.1,h.2.1,h'⟩
    · exact hr _ _ _ ⟨h.1,h.2.1,h'⟩

theorem CoverBy.apply {accept : Box → Prop} {z : Box} (h : CoverBy accept z)
    {goal : ℝ → ℝ → ℝ → Prop}
    (leaf : ∀ w : Box, accept w → ∀ p a b, w.Has p a b → goal p a b)
    (p a b : ℝ) (inside : z.Has p a b) : goal p a b := by
  obtain ⟨w,hw,hx⟩ := h _ _ _ inside
  exact leaf w hw _ _ _ hx

end DyadicCertificate.ExactBoxes
end

section
namespace OMA.S_mo_385193
open DyadicCertificate.ExactBoxes
open DyadicCertificate.ExactBoxes.GradBoxes

theorem gradient_accepted_sound (z : Box) (ok : gradient z = true)
    (p a b : ℝ) (inside : z.Has p a b) : OrderedGoal p a b := by
  intro m hm hm8 hf hQ _
  have hv := (gradient_cases ok).1.1
  have ctx := LeafContext.of_scores hv inside hm hm8 hf hQ
  have hhalf : (1/2:ℝ)^p/2 ≤ m := by
    have h := hQ (1/2) (by norm_num [Set.mem_Icc])
    simp only [halfMassScore, show 1-(1/2:ℝ) = 1/2 by norm_num] at h
    linarith
  have ps := params_stationary hv.1 inside.1.1 inside.1.2
  have l0 := params_l_nonneg (P:=z.p.left) (Q:=z.p.right) (by have := hv.1.trans hv.2.1; have := scale_pos; omega)
  have hstation := stationary_interval
    (p := p) ((by simpa using valR_le.mpr hv.1 : 2 ≤ valR z.p.left).trans inside.1.1)
  have p0 : 0 ≤ z.p.left := by have := hv.1; have := scale_pos; omega
  exact gradient_integer_leaf ctx
    (norm_mass_sound_raw checker_power_sound l0
      (ps.1.trans hstation.2) p0 inside.1.1 hhalf hf) ok

theorem main_of_gradient_cover
    (cert : CoverBy (fun z => (classify z).isSome = true ∨ gradient z = true) root) :
    ∀ p : ℝ, 1 < p →
      ∃ x ∈ Set.Icc (1 / 2 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1,
        Admissible (threeLevels x q) ∧
        ∀ w : Law, Admissible w → spread p w ≤ spread p (threeLevels x q) := by
  apply main_of_cover
  refine cert.apply (goal := OrderedGoal) ?_
  intro z h p a b hi
  rcases h with h | h
  · exact accepted_sound z h p a b hi
  · exact gradient_accepted_sound z h p a b hi

end OMA.S_mo_385193
end

section
namespace DyadicCertificate.ExactBoxes

/-- Replaying an untrusted partition need not recompute the (unsuccessful)
classifier at an internal box. -/
theorem verify_split {n : ℕ} {z : Box} (hL : verify n (splitBox z).1 = true)
    (hR : verify n (splitBox z).2 = true) : verify (n+1) z = true := by
  simp [verify, hL, hR]

/-- A leaf certificate can omit tests for earlier cases of the classifier. -/
theorem accepted_of_case (z : Box) (hz : Valid z)
    (h : z.b.right ≤ z.a.left ∨ DirectTest z ∨ EndpointTest z ∨ QuadraticTest z) :
    (classify z).isSome = true := by
  by_cases h₁ : z.b.right ≤ z.a.left
  · simp [classify,hz,classifyCore,h₁]
  by_cases h₂ : DirectTest z
  · dsimp only [DirectTest] at h₂
    simp [classify,hz,classifyCore,h₁,h₂]
  by_cases h₃ : EndpointTest z
  · dsimp only [DirectTest] at h₂
    dsimp only [EndpointTest] at h₃
    simp [classify,hz,classifyCore,h₁,h₂,h₃]
  have h₄ : QuadraticTest z := h.resolve_left h₁ |>.resolve_left h₂ |>.resolve_left h₃
  dsimp only [DirectTest] at h₂
  dsimp only [EndpointTest] at h₃
  dsimp only [QuadraticTest] at h₄
  simp only [classify, if_pos hz, classifyCore, if_neg h₁, if_neg h₂, if_neg h₃, Bool.and_eq_true, if_pos h₄]
  rfl

theorem verify_leaf_of_case (z : Box) (n : ℕ) (hz : Valid z)
    (h : z.b.right ≤ z.a.left ∨ DirectTest z ∨ EndpointTest z ∨ QuadraticTest z) :
    verify n z = true := by
  have hs := accepted_of_case z hz h
  cases n <;> simp [verify,hs]

end DyadicCertificate.ExactBoxes
end

section
namespace DyadicCertificate.ExactBoxes.GradCache

private abbrev cert (z : Box) :=
  CoverBy (fun w => (classify w).isSome = true ∨ GradBoxes.gradient w = true) z

private def midPoint (i : Axis) (z : Box) : ℤ :=
  let v := match i with | .p => z.p | .a => z.a | .b => z.b
  (v.left+v.right)/2

private theorem midJoin (i : Axis) {z : Box}
    (l : cert (face i (midPoint i z) z).1) (r : cert (face i (midPoint i z) z).2) : cert z :=
  CoverBy.cut i _ l r

private def boxN (P Q A C B D : ℤ) : Box :=
  let u : ℤ := 140737488355328
  ⟨⟨P*u,Q*u⟩,⟨A*u,C*u⟩,⟨B*u,D*u⟩⟩

private inductive Mark where | x | d | e | q | g
private inductive Plan where
  | tip (m : Mark)
  | cutBox (i : Axis) (l r : Plan)

private abbrev x := Plan.tip .x
private abbrev d := Plan.tip .d
private abbrev e := Plan.tip .e
private abbrev q := Plan.tip .q
private abbrev g := Plan.tip .g
private abbrev p := Plan.cutBox .p
private abbrev a := Plan.cutBox .a
private abbrev b := Plan.cutBox .b

private def directB (z : Box) := @decide (DirectTest z) (by unfold DirectTest; infer_instance)
private def endpointB (z : Box) := @decide (EndpointTest z) (by unfold EndpointTest; infer_instance)
private def quadraticB (z : Box) := @decide (QuadraticTest z) (by unfold QuadraticTest; infer_instance)

private def atMark (z : Box) : Mark → Bool
  | .x => decide (Valid z) && decide (z.b.right ≤ z.a.left)
  | .d => decide (Valid z) && directB z
  | .e => decide (Valid z) && endpointB z
  | .q => decide (Valid z) && quadraticB z
  | .g => GradBoxes.gradient z

private theorem mark_sound (z : Box) (m : Mark) (h : atMark z m = true) : cert z := by
  apply CoverBy.leaf
  cases m with
  | x =>
    simp only [atMark, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inl (accepted_of_case z h.1 (Or.inl h.2))
  | d =>
    simp only [atMark, directB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inl (accepted_of_case z h.1 (.inr (.inl h.2)))
  | e =>
    simp only [atMark, endpointB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inl (accepted_of_case z h.1 (.inr (.inr (.inl h.2))))
  | q =>
    simp only [atMark, quadraticB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inl (accepted_of_case z h.1 (.inr (.inr (.inr h.2))))
  | g => exact Or.inr h

private def runPlan (z : Box) : Plan → Bool
  | .tip m => atMark z m
  | .cutBox i l r =>
    let f := face i (midPoint i z) z
    runPlan f.1 l && runPlan f.2 r

private theorem checked {z : Box} (pl : Plan) (h : runPlan z pl = true) : cert z := by
  induction pl generalizing z with
  | tip m => exact mark_sound z m h
  | cutBox i l r hl hr =>
    change (_ && _) = true at h
    simp only [Bool.and_eq_true] at h
    exact midJoin i (hl h.1) (hr h.2)


set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v0 : cert (boxN 262144 294912 0 16384 0 32768) :=
  checked (b (a d (b x d)) (a g (b g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v1 : cert (boxN 262144 294912 16384 32768 0 16384) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v2 : cert (boxN 262144 294912 16384 24576 16384 32768) :=
  checked (b (p (a d (b x d)) (a (b d g) (b x (a (b d d) (b x q))))) (p g (a g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v3 : cert (boxN 262144 294912 24576 32768 16384 24576) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v4 : cert (boxN 262144 278528 24576 32768 24576 32768) :=
  checked (a (b (p d (a d (b x d))) g) (b x (p (a d (b x d)) (a (b d g) (b x (a d d)))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v5 : cert (boxN 278528 294912 24576 32768 24576 32768) :=
  checked (a (b (a (b q g) q) g) (b x q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v6 : cert (boxN 262144 294912 0 8192 32768 49152) :=
  checked (b g (p (a g g) (a g (b g g)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v7 : cert (boxN 262144 294912 8192 16384 32768 49152) :=
  checked (b (p g (a g (b g g))) (p (a g (b g g)) (a (b g g) (b g (a g (b g g)))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v8 : cert (boxN 262144 278528 0 8192 49152 57344) :=
  checked (a (b g (p g (a g g))) (b g (p g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v9 : cert (boxN 278528 294912 0 8192 49152 57344) :=
  checked (a (b g (a (b g g) (b g g))) (b (a g g) (a (b g g) (b g g)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v10 : cert (boxN 262144 278528 0 4096 57344 61440) :=
  checked (p (a (b g g) (b g g)) (a (b g g) (b g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v11 : cert (boxN 262144 270336 0 2048 61440 63488) :=
  checked (p (a (b e e) g) (a (b e e) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v12 : cert (boxN 262144 270336 0 2048 63488 65536) :=
  checked (p (a (b (p e e) (p e e)) g) (a (b (a (b e e) g) (a (b (p e e) (p e e)) g)) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v13 : cert (boxN 262144 270336 2048 4096 61440 65536) :=
  checked (b g g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v14 : cert (boxN 270336 278528 0 2048 61440 63488) :=
  checked (a (b g (p g g)) (b g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v15 : cert (boxN 270336 278528 0 1024 63488 64512) :=
  checked (p (a (b e (p e e)) g) (a (b g (p e e)) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v16 : cert (boxN 270336 278528 0 1024 64512 65536) :=
  checked (p (a (b (p e e) (p e e)) g) (a (b (p e e) (p e (a (b e e) g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v17 : cert (boxN 270336 278528 1024 2048 63488 65536) :=
  checked (b g g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v18 : cert (boxN 270336 278528 2048 4096 61440 65536) :=
  checked (b g g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v19 : cert (boxN 262144 278528 4096 8192 57344 65536) :=
  checked (b (p (a g g) (a (b g g) g)) (p g (a (b g g) g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v20 : cert (boxN 278528 294912 0 4096 57344 61440) :=
  checked (a (b (p g g) (p g (a g g))) (b (p g g) (p g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v21 : cert (boxN 278528 294912 0 2048 61440 63488) :=
  checked (p (a (b g (p g g)) (b g g)) (a (b g (p (a g g) (a g g))) (b g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v22 : cert (boxN 278528 286720 0 1024 63488 64512) :=
  checked (p (a (b g (p e e)) g) (a (b g (p g g)) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v23 : cert (boxN 278528 282624 0 1024 64512 65536) :=
  checked (a (b (p (a (b e e) g) (a (b e e) g)) (p (a (b e (p e e)) g) (a (b (p e e) (p e e)) g))) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v24 : cert (boxN 282624 286720 0 512 64512 65024) :=
  checked (p (a (b e (p e e)) g) (a (b g (p e e)) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v25 : cert (boxN 282624 286720 0 512 65024 65536) :=
  checked (p (a (b (p e e) (p e e)) g) (a (b (p e e) (p e (a (b e e) g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v26 : cert (boxN 282624 286720 512 1024 64512 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v27 : cert (boxN 278528 286720 1024 2048 63488 65536) :=
  checked (b g g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v28 : cert (boxN 286720 294912 0 1024 63488 64512) :=
  checked (p (a (b g (p g (a g g))) g) (a (b g (p (a g g) (a g g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v29 : cert (boxN 286720 290816 0 512 64512 65024) :=
  checked (p (a (b g (p e e)) g) (a (b g (p (a g g) (a g g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v30 : cert (boxN 286720 288768 0 512 65024 65536) :=
  checked (a (b (p e (a (b e e) g)) (p (a (b e e) g) (a (b e (p e e)) g))) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v31 : cert (boxN 288768 290816 0 256 65024 65280) :=
  checked (p (a (b e e) g) (a (b g (p e e)) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v32 : cert (boxN 288768 290816 0 256 65280 65536) :=
  checked (p (a (b (p e e) (p e e)) g) (a (b (p e e) (p e e)) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v33 : cert (boxN 288768 290816 256 512 65024 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v34 : cert (boxN 286720 290816 512 1024 64512 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v35 : cert (boxN 290816 294912 0 512 64512 65024) :=
  checked (p (a (b g (p (a g g) (a g g))) g) (a (b g (p (a g g) (a g g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v36 : cert (boxN 290816 292864 0 256 65024 65280) :=
  checked (p (a (b g (p e e)) g) (a (b g (p e (a g g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v37 : cert (boxN 290816 291840 0 256 65280 65536) :=
  checked (a (b (p e e) (p (a (b e e) g) (a (b e e) g))) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v38 : cert (boxN 291840 292864 0 256 65280 65536) :=
  checked (a (b (p (a (b e e) g) (a (b e e) g)) (p (a (b e (p e e)) g) (a (b (p e e) (p e e)) g))) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v39 : cert (boxN 290816 292864 256 512 65024 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v40 : cert (boxN 292864 294912 0 256 65024 65280) :=
  checked (p (a (b g (p (a g g) (a g g))) g) (a (b g (p (a g g) (a g g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v41 : cert (boxN 292864 293888 0 128 65280 65408) :=
  checked (p (a (b g (p e e)) g) (a (b g (p e e)) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v42 : cert (boxN 292864 293888 0 128 65408 65536) :=
  checked (p (a (b (p e e) (p e e)) g) (a (b (p e e) (p (a (b e e) g) (a (b e e) g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v43 : cert (boxN 292864 293888 128 256 65280 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v44 : cert (boxN 293888 294912 0 128 65280 65408) :=
  checked (p (a (b g (p e (a g g))) g) (a (b g (p (a g g) (a g g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v45 : cert (boxN 293888 294400 0 128 65408 65536) :=
  checked (a (b (p (a (b e e) g) (a (b e e) g)) (p (a (b e (p e e)) g) (a (b (p e e) (p e e)) g))) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v46 : cert (boxN 294400 294912 0 64 65408 65472) :=
  checked (p (a (b g (p e e)) g) (a (b g (p e e)) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v47 : cert (boxN 294400 294912 0 64 65472 65536) :=
  checked (p (a (b (p e e) (p e e)) g) (a (b (p e e) (p (a (b e e) g) (a (b e e) g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v48 : cert (boxN 294400 294912 64 128 65408 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v49 : cert (boxN 293888 294912 128 256 65280 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v50 : cert (boxN 292864 294912 256 512 65024 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v51 : cert (boxN 290816 294912 512 1024 64512 65536) :=
  checked (b g (p g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v52 : cert (boxN 286720 294912 1024 2048 63488 65536) :=
  checked (b g (p g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v53 : cert (boxN 278528 294912 2048 4096 61440 65536) :=
  checked (b (p g g) (p g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v54 : cert (boxN 278528 294912 4096 8192 57344 65536) :=
  checked (b (a (b (p g g) (p g g)) (b g g)) (a (b g (p g g)) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v55 : cert (boxN 262144 278528 8192 16384 49152 57344) :=
  checked (a (b g (p g g)) (b g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v56 : cert (boxN 278528 294912 8192 16384 49152 57344) :=
  checked (a (b (a (b g g) (b g g)) (a (b g g) (b g g))) (b (a (b g g) (b g g)) (a (b g g) (b g g)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v57 : cert (boxN 262144 294912 8192 16384 57344 65536) :=
  checked (p (a (b g g) (b g g)) (a (b (a (b g g) g) g) (b g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v58 : cert (boxN 262144 294912 16384 24576 32768 40960) :=
  checked (p (a g g) (a (b g g) (b g (a g (b g g))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v59 : cert (boxN 262144 278528 16384 24576 40960 49152) :=
  checked (a (b g g) (b g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v60 : cert (boxN 278528 294912 16384 24576 40960 49152) :=
  checked (a (b (a g (b g g)) (a (b g g) (b g g))) (b (a (b g g) (b g g)) (a (b g g) (b g g)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v61 : cert (boxN 262144 278528 24576 32768 32768 40960) :=
  checked (a (b g g) (b g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v62 : cert (boxN 278528 294912 24576 28672 32768 40960) :=
  checked (b (a g (b g g)) (a (b g g) (b g (p g q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v63 : cert (boxN 278528 294912 28672 32768 32768 40960) :=
  checked (b (a (b g (p g q)) q) (a (b (p g q) (p g q)) (b (p q q) g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v64 : cert (boxN 262144 294912 24576 32768 40960 49152) :=
  checked (p (a (b g g) (b g g)) (a (b (a (b g g) (b g g)) (a (b g g) g)) (b (a (b g g) (b g g)) g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v65 : cert (boxN 262144 294912 16384 24576 49152 57344) :=
  checked (p (a (b g g) (b g g)) (a (b (a (b g g) (b g g)) (a g g)) (b (a g g) g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v66 : cert (boxN 262144 294912 16384 24576 57344 65536) :=
  checked (p (a g g) (a (b g g) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v67 : cert (boxN 262144 294912 24576 32768 49152 65536) :=
  checked (b (p (a g g) (a (b g g) (b g g))) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v68 : cert (boxN 262144 294912 32768 65536 0 32768) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v69 : cert (boxN 262144 278528 32768 36864 32768 40960) :=
  checked (b (p (a (b d d) (b x d)) (a (b (a (b d d) (b x d)) g) (b x (a (b d d) q)))) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v70 : cert (boxN 262144 278528 36864 40960 32768 40960) :=
  checked (b x (p (a (b d d) (b x d)) (a (b (a (b d d) d) g) (b x (a d d))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v71 : cert (boxN 278528 294912 32768 40960 32768 40960) :=
  checked (a (b q (a (b q q) q)) (b x q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v72 : cert (boxN 262144 294912 32768 40960 40960 49152) :=
  checked (p (a g g) (a (b (a g g) g) (b g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v73 : cert (boxN 262144 294912 40960 49152 32768 40960) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v74 : cert (boxN 262144 294912 40960 49152 40960 49152) :=
  checked (p (a (b (p (a d d) (a (b d d) (b x d))) g) (b x (p d d))) (a (b q g) (b x (a (b q q) q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v75 : cert (boxN 262144 294912 32768 49152 49152 65536) :=
  checked (a (b (p g g) g) (b g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v76 : cert (boxN 262144 294912 49152 65536 32768 65536) :=
  checked (b x (a (b (p (a (b d d) d) (a (b (a d d) d) (b x d))) g) (b x (p d d)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v77 : cert (boxN 294912 311296 0 16384 0 32768) :=
  checked (b (a d (b x d)) (a (b d g) (b g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v78 : cert (boxN 294912 311296 16384 32768 0 16384) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v79 : cert (boxN 294912 311296 16384 24576 16384 32768) :=
  checked (b (a (b d q) (b x q)) (a (b g (a (b g (p g q)) (b q (p q q)))) (b q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v80 : cert (boxN 294912 311296 24576 32768 16384 32768) :=
  checked (b x (a (b q q) (b x q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v81 : cert (boxN 294912 311296 0 8192 32768 49152) :=
  checked (b g (a (b g g) (b g (a g (b g g))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v82 : cert (boxN 294912 311296 8192 16384 32768 40960) :=
  checked (a (b g g) (b (a g (b g (p g g))) (a (b g (p g g)) (b (p g g) (p g g))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v83 : cert (boxN 294912 311296 8192 12288 40960 49152) :=
  checked (b (a g (b g (p g g))) (a (b (p g g) (p g g)) (b (p g g) (p g g)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v84 : cert (boxN 294912 311296 12288 16384 40960 45056) :=
  checked (a (b (p g g) (p g g)) (b (p g g) (p g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v85 : cert (boxN 294912 311296 12288 16384 45056 49152) :=
  checked (a (b (p g g) (p g g)) (b (p g g) (p (a g (b g g)) g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v86 : cert (boxN 294912 311296 0 4096 49152 57344) :=
  checked (b (a g (b g g)) (a (b g g) (b g (p g g)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v87 : cert (boxN 294912 311296 4096 8192 49152 57344) :=
  checked (b (a (b g (p g g)) (b (p g g) (p g g))) (a (b (p g g) (p g g)) (b (p g g) (p g g)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v88 : cert (boxN 294912 311296 0 4096 57344 61440) :=
  checked (a (b (p g g) (p (a (b g g) (b g g)) g)) (b (p (a g g) g) (p (a (b g g) g) g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v89 : cert (boxN 294912 311296 0 2048 61440 63488) :=
  checked (p (a (b (p g e) (p (a (b g g) g) g)) (b g g)) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v90 : cert (boxN 294912 303104 0 1024 63488 64512) :=
  checked (p (a (b g (p (a g g) g)) g) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v91 : cert (boxN 294912 299008 0 512 64512 65024) :=
  checked (p (a (b g (p (a g g) g)) g) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v92 : cert (boxN 294912 296960 0 256 65024 65280) :=
  checked (p (a (b g (p (a g g) (a g g))) g) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v93 : cert (boxN 294912 295936 0 128 65280 65408) :=
  checked (p (a (b g (p (a g g) (a g g))) g) (a (b g (p (a g g) (a g g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v94 : cert (boxN 294912 295424 0 64 65408 65472) :=
  checked (p (a (b g (p e e)) g) (a (b g (p (a g g) (a g g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v95 : cert (boxN 294912 295168 0 64 65472 65536) :=
  checked (a (b (p (a (b e e) g) (a (b e e) g)) (p (a (b e (p e e)) g) (a (b (p e e) (p e e)) g))) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v96 : cert (boxN 295168 295424 0 32 65472 65504) :=
  checked (p (a (b e (p e e)) g) (a (b g (p e e)) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v97 : cert (boxN 295168 295424 0 32 65504 65536) :=
  checked (p (a (b (p e e) (p e e)) g) (a (b (p e e) (p (a (b e e) g) (a (b e e) g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v98 : cert (boxN 295168 295424 32 64 65472 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v99 : cert (boxN 294912 295424 64 128 65408 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v100 : cert (boxN 295424 295936 0 64 65408 65472) :=
  checked (p (a (b g (p (a g g) (a g g))) g) (a (b g (p (a g g) (a g g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v101 : cert (boxN 295424 295680 0 32 65472 65504) :=
  checked (p (a (b g (p e e)) g) (a (b g (p (a g g) (a g g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v102 : cert (boxN 295424 295552 0 32 65504 65536) :=
  checked (a (b (p (a (b e e) g) (a (b e e) g)) (p (a (b e (p e e)) g) (a (b (p e e) (p e e)) g))) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v103 : cert (boxN 295552 295680 0 16 65504 65520) :=
  checked (p (a (b e (p e e)) g) (a (b g (p e e)) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v104 : cert (boxN 295552 295680 0 16 65520 65536) :=
  checked (p (a (b (p e e) (p e e)) g) (a (b (p e e) (p (a (b e e) g) (a (b e e) g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v105 : cert (boxN 295552 295680 16 32 65504 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v106 : cert (boxN 295424 295680 32 64 65472 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v107 : cert (boxN 295680 295936 0 32 65472 65504) :=
  checked (p (a (b g (p (a g g) (a g g))) g) (a (b g (p (a g g) (a g g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v108 : cert (boxN 295680 295808 0 16 65504 65520) :=
  checked (p (a (b g (p e e)) g) (a (b g (p (a g g) (a g g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v109 : cert (boxN 295680 295744 0 16 65520 65536) :=
  checked (a (b (p (a (b e e) g) (a (b e e) g)) (p (a (b e (p e e)) g) (a (b (p e e) (p e e)) g))) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v110 : cert (boxN 295744 295808 0 8 65520 65528) :=
  checked (p (a (b e (p e e)) g) (a (b g (p e e)) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v111 : cert (boxN 295744 295808 0 8 65528 65536) :=
  checked (p (a (b (p e e) (p e e)) g) (a (b (p e e) (p e (a (b e e) g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v112 : cert (boxN 295744 295808 8 16 65520 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v113 : cert (boxN 295680 295808 16 32 65504 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v114 : cert (boxN 295808 295936 0 16 65504 65520) :=
  checked (p (a (b g (p (a g g) (a g g))) g) (a (b g (p (a g g) g)) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v115 : cert (boxN 295808 295872 0 8 65520 65528) :=
  checked (p (a (b g (p e e)) g) (a (b g (p (a g g) (a g g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v116 : cert (boxN 295808 295840 0 8 65528 65536) :=
  checked (a (b (p e (a (b e e) g)) (p (a (b e e) g) (a (b e (p e e)) g))) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v117 : cert (boxN 295840 295872 0 4 65528 65532) :=
  checked (p (a (b e (p e e)) g) (a (b g (p e e)) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v118 : cert (boxN 295840 295872 0 4 65532 65536) :=
  checked (p (a (b (p e e) (p e e)) g) (a (b (p e e) (p e e)) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v119 : cert (boxN 295840 295872 4 8 65528 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v120 : cert (boxN 295808 295872 8 16 65520 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v121 : cert (boxN 295872 295936 0 8 65520 65528) :=
  checked (p (a (b g (p (a g g) (a g g))) g) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v122 : cert (boxN 295872 295904 0 4 65528 65532) :=
  checked (p (a (b g (p e e)) g) (a (b g (p e e)) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v123 : cert (boxN 295872 295888 0 4 65532 65536) :=
  checked (a (b (p e e) (p (a (b e e) g) (a (b e e) g))) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v124 : cert (boxN 295888 295904 0 4 65532 65536) :=
  checked (a (b (p (a (b e e) g) e) (p (a (b e (p e e)) g) e)) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v125 : cert (boxN 295872 295904 4 8 65528 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v126 : cert (boxN 295904 295936 0 8 65528 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v127 : cert (boxN 295872 295936 8 16 65520 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v128 : cert (boxN 295808 295936 16 32 65504 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v129 : cert (boxN 295680 295936 32 64 65472 65536) :=
  checked (b g (p g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v130 : cert (boxN 295424 295936 64 128 65408 65536) :=
  checked (b g (p g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v131 : cert (boxN 294912 295936 128 256 65280 65536) :=
  checked (b g (p g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v132 : cert (boxN 295936 296960 0 256 65280 65536) :=
  checked (a (b g (p (a (b g (p (a (b g (p g g)) g) g)) g) g)) (b g (p g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v133 : cert (boxN 294912 296960 256 512 65024 65536) :=
  checked (b g (p g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v134 : cert (boxN 296960 299008 0 512 65024 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v135 : cert (boxN 294912 299008 512 1024 64512 65536) :=
  checked (b g (p g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v136 : cert (boxN 299008 303104 0 1024 64512 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v137 : cert (boxN 294912 303104 1024 2048 63488 65536) :=
  checked (b g (p g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v138 : cert (boxN 303104 311296 0 2048 63488 65536) :=
  checked g (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v139 : cert (boxN 294912 311296 2048 4096 61440 65536) :=
  checked (b (p (a (b g g) g) g) (p (a (b g (p g g)) g) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v140 : cert (boxN 294912 311296 4096 8192 57344 65536) :=
  checked (b (a (b (p (a g g) g) (p g g)) (b (p g g) (p g g))) (a (b (p g g) (p g g)) (b g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v141 : cert (boxN 294912 311296 8192 12288 49152 57344) :=
  checked (b (a (b (p g g) (p g g)) (b (p g g) (p g g))) (a (b (p g g) (p g g)) (b (p g g) (p g g)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v142 : cert (boxN 294912 311296 12288 16384 49152 53248) :=
  checked (a (b (p g g) (p (a g g) g)) (b (p (a g g) g) (p (a g g) g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v143 : cert (boxN 294912 311296 12288 16384 53248 57344) :=
  checked (a (b (p g g) (p g g)) (b (p g g) (p g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v144 : cert (boxN 294912 311296 8192 12288 57344 65536) :=
  checked (b (a (b (p g g) (p g g)) (b (p g g) g)) (a (b g g) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v145 : cert (boxN 294912 311296 12288 16384 57344 65536) :=
  checked (b (a (b (p g g) g) (b (p g g) g)) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v146 : cert (boxN 294912 311296 16384 20480 32768 36864) :=
  checked (a (b (p g q) (p g q)) (b (p g q) (p g q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v147 : cert (boxN 294912 311296 16384 20480 36864 40960) :=
  checked (a (b (p g g) (p g g)) (b (p (a g (b g (p g q))) q) (p (a (b g g) (b (p g q) (p g q))) q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v148 : cert (boxN 294912 311296 20480 24576 32768 36864) :=
  checked (a (b q (p q q)) q) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v149 : cert (boxN 294912 311296 20480 24576 36864 40960) :=
  checked (a (b (p (a (b q (p q q)) q) q) (p (a (b (p g q) (p g q)) (b q (p q q))) q)) q) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v150 : cert (boxN 294912 311296 16384 18432 40960 45056) :=
  checked (b (p (a g (b g g)) g) (p (a g (b g (p g g))) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v151 : cert (boxN 294912 311296 18432 20480 40960 43008) :=
  checked (p (a (b (p g g) (p g g)) (b (p g g) (p g g))) (a (b q g) q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v152 : cert (boxN 294912 311296 18432 20480 43008 45056) :=
  checked (p (a (b (p g g) (p g g)) (b (p g g) (p g g))) (a (b g g) q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v153 : cert (boxN 294912 311296 16384 18432 45056 49152) :=
  checked (b (p (a (b g g) (b (p g g) (p g g))) g) (p (a (b g g) (b g g)) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v154 : cert (boxN 294912 311296 18432 20480 45056 47104) :=
  checked (p (a (b (p g g) (p g g)) (b (p g g) (p g g))) (a g (b g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v155 : cert (boxN 294912 311296 18432 20480 47104 49152) :=
  checked (p (a (b (p g g) g) (b (p g g) (p g g))) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v156 : cert (boxN 294912 311296 20480 22528 40960 43008) :=
  checked (p (a (b (p g q) (p g q)) (b (p g q) (p g q))) q) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v157 : cert (boxN 294912 311296 20480 22528 43008 45056) :=
  checked (p (a (b (p g g) (p g g)) (b (p g q) (p g q))) q) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v158 : cert (boxN 294912 311296 22528 24576 40960 45056) :=
  checked (b (p q q) (p (a (b (p q q) (p g q)) q) q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v159 : cert (boxN 294912 311296 20480 22528 45056 47104) :=
  checked (p (a (b (p g g) (p g g)) (b (p g q) (p g g))) q) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v160 : cert (boxN 294912 311296 20480 22528 47104 49152) :=
  checked (p (a (b (p g g) (p g g)) (b (p g g) (p g g))) (a g q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v161 : cert (boxN 294912 311296 22528 24576 45056 47104) :=
  checked (p (a (b (p g q) (p g q)) (b (p q q) (p g q))) q) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v162 : cert (boxN 294912 311296 22528 24576 47104 49152) :=
  checked (p (a (b (p g q) (p g q)) (b (p g q) (p g q))) q) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v163 : cert (boxN 294912 311296 24576 32768 32768 40960) :=
  checked (a (b q q) (b q q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v164 : cert (boxN 294912 311296 24576 32768 40960 49152) :=
  checked (a (b q (a (b (p q q) (p (a (b q g) q) q)) (b q q))) (b q (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v165 : cert (boxN 294912 311296 16384 20480 49152 53248) :=
  checked (a (b (p (a (b g g) (b g g)) g) (p g g)) (b (p (a g g) g) (p g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v166 : cert (boxN 294912 311296 16384 20480 53248 57344) :=
  checked (a (b (p g g) (p g g)) (b (p g g) (p g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v167 : cert (boxN 294912 311296 20480 24576 49152 57344) :=
  checked (b (a (b (p (a g g) g) (p g g)) (b (p g q) (p g g))) (a (b (p g g) g) (b (p g g) g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v168 : cert (boxN 294912 311296 16384 24576 57344 65536) :=
  checked (a (b (a g g) g) (b g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v169 : cert (boxN 294912 311296 24576 28672 49152 57344) :=
  checked (b (a (b (p g q) (p g q)) (b (p g q) (p g q))) (a (b (p g g) g) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v170 : cert (boxN 294912 311296 28672 32768 49152 57344) :=
  checked (b (a (b (p q q) (p g q)) (b q g)) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v171 : cert (boxN 294912 311296 24576 32768 57344 65536) :=
  checked (a g g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v172 : cert (boxN 294912 311296 32768 65536 0 32768) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v173 : cert (boxN 294912 311296 32768 49152 32768 49152) :=
  checked (a (b (a (b q q) (b x q)) (a (b q (a (b q q) q)) (b q q))) (b x (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v174 : cert (boxN 294912 311296 32768 49152 49152 65536) :=
  checked (a (b (a (b (a (b q g) g) g) g) g) (b g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v175 : cert (boxN 294912 311296 49152 65536 32768 65536) :=
  checked (b x (a (b (a (b d d) d) d) (b x d))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v176 : cert (boxN 311296 327680 0 16384 0 32768) :=
  checked (b (a d (b x d)) (a (b g g) (b g (a g (b q q))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v177 : cert (boxN 311296 327680 16384 32768 0 32768) :=
  checked (b x (a (b (a (b q q) (b x q)) (a (b q q) (b q q))) (b x (a (b q q) (b x q))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v178 : cert (boxN 311296 327680 0 8192 32768 49152) :=
  checked (b g (a g (b g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v179 : cert (boxN 311296 327680 8192 16384 32768 40960) :=
  checked (a (b g g) (b (a g q) (a (b g g) (b q (p q q))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v180 : cert (boxN 311296 327680 8192 12288 40960 49152) :=
  checked (b (a g (b g g)) (a g (b g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v181 : cert (boxN 311296 327680 12288 16384 40960 49152) :=
  checked (b (a (b (p g q) (p g g)) (b (p g q) (p g q))) (a (b (p g g) g) (b (p g q) (p g q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v182 : cert (boxN 311296 327680 0 8192 49152 65536) :=
  checked (b (a (b g g) (b g g)) (a (b g g) (b g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v183 : cert (boxN 311296 327680 8192 16384 49152 65536) :=
  checked (b (a (b (a g (b g g)) (a g g)) (b (a (b g g) (b g g)) (a g g))) (a (b g g) (b g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v184 : cert (boxN 311296 327680 16384 24576 32768 49152) :=
  checked (b (a (b q q) (b q q)) (a (b (a (b q (p q q)) q) (a (b (p g q) (p g q)) (b q q))) (b q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v185 : cert (boxN 311296 327680 24576 32768 32768 49152) :=
  checked (b (a (b q q) (b q q)) (a (b q q) (b q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v186 : cert (boxN 311296 327680 16384 24576 49152 65536) :=
  checked (b (a (b (a (b (p g q) g) (b (p q q) g)) g) (b (a (b q q) (b q q)) g)) (a g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v187 : cert (boxN 311296 327680 24576 32768 49152 65536) :=
  checked (b (a (b (a (b q q) q) g) (b q g)) g) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v188 : cert (boxN 311296 327680 32768 65536 0 32768) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v189 : cert (boxN 311296 327680 32768 49152 32768 49152) :=
  checked (a (b (a (b q q) (b x q)) (a (b q q) (b q q))) (b x (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v190 : cert (boxN 311296 327680 32768 49152 49152 65536) :=
  checked (a (b (a g g) g) (b g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v191 : cert (boxN 311296 327680 49152 65536 32768 65536) :=
  checked (b x (a (b (a (b d d) d) d) d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v192 : cert (boxN 327680 393216 0 16384 0 16384) :=
  checked (a (b d d) (b x (p (a d d) q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v193 : cert (boxN 327680 393216 0 8192 16384 32768) :=
  checked (b (p g g) (p g (a g (b d g)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v194 : cert (boxN 327680 393216 8192 16384 16384 24576) :=
  checked (p (a g (b q q)) (a g (b q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v195 : cert (boxN 327680 393216 8192 16384 24576 32768) :=
  checked (p (a (b g (p q q)) (b (p q q) (p q q))) (a (b (p q q) (p q q)) (b q (p q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v196 : cert (boxN 327680 393216 16384 32768 0 16384) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v197 : cert (boxN 327680 393216 16384 24576 16384 24576) :=
  checked (p (a (b q q) (b x q)) (a (b q q) (b x q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v198 : cert (boxN 327680 393216 16384 24576 24576 32768) :=
  checked (p (a (b (p q q) (p q q)) (b (p q q) (p q q))) (a (b q (p q q)) (b q (p q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v199 : cert (boxN 327680 393216 24576 32768 16384 32768) :=
  checked (b x (p (a (b q (p q q)) (b x (p q q))) (a (b q (p q q)) (b x (p q q))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v200 : cert (boxN 327680 393216 0 8192 32768 49152) :=
  checked (b (p (a g (b g g)) (a g (b g g))) (p (a (b g g) (b (p g g) (p g g))) (a g (b g g)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v201 : cert (boxN 327680 393216 8192 16384 32768 40960) :=
  checked (p (a (b (p q q) (p g q)) (b (p q q) (p q q))) (a (b (p q q) (p q q)) (b (p q q) (p q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v202 : cert (boxN 327680 393216 8192 16384 40960 49152) :=
  checked (p (a (b (p g q) (p g q)) (b (p q q) (p q q))) (a (b (p q q) g) (b (p q q) (p q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v203 : cert (boxN 327680 393216 0 8192 49152 65536) :=
  checked (b (p (a (b g g) (b g g)) (a g g)) (p (a (b g g) (b g g)) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v204 : cert (boxN 327680 393216 8192 16384 49152 65536) :=
  checked (b (p (a (b (p g g) g) (b (p g q) (p g g))) (a g (b g g))) (p (a (b g g) (b g g)) (a g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v205 : cert (boxN 327680 393216 16384 24576 32768 40960) :=
  checked (p (a (b (p q q) (p q q)) (b (p q q) (p q q))) (a (b (p q q) (p q q)) (b (p q q) q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v206 : cert (boxN 327680 393216 16384 24576 40960 49152) :=
  checked (p (a (b (p q q) (p q q)) (b (p q q) (p q q))) (a (b q q) (b q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v207 : cert (boxN 327680 393216 24576 32768 32768 40960) :=
  checked (p (a (b (p q q) (p q q)) (b (p q q) (p q q))) (a (b (p q q) q) (b (p q q) (p q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v208 : cert (boxN 327680 393216 24576 32768 40960 49152) :=
  checked (p (a (b (p q q) (p q q)) (b (p q q) (p q q))) (a (b (p q q) (p q q)) (b (p q q) (p q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v209 : cert (boxN 327680 393216 16384 24576 49152 57344) :=
  checked (p (a (b (p q q) (p g q)) (b (p q q) (p g q))) (a (b q q) (b q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v210 : cert (boxN 327680 393216 16384 24576 57344 65536) :=
  checked (p (a (b g g) g) (a g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v211 : cert (boxN 327680 393216 24576 32768 49152 65536) :=
  checked (b (p (a (b (p q q) (p q q)) (b (p q q) g)) (a (b (p q q) g) g)) (p g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v212 : cert (boxN 327680 393216 32768 65536 0 32768) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v213 : cert (boxN 327680 393216 32768 40960 32768 40960) :=
  checked (p (a (b (p q q) (p q q)) (b x (p q q))) (a (b q (p q q)) (b x q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v214 : cert (boxN 327680 393216 32768 40960 40960 49152) :=
  checked (p (a (b (p q q) (p q q)) (b (p q q) (p q q))) (a (b (p q q) (p q q)) (b q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v215 : cert (boxN 327680 393216 40960 49152 32768 49152) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v216 : cert (boxN 327680 393216 32768 49152 49152 65536) :=
  checked (a (b (p (a (b (p q q) g) g) g) (p g g)) (b (p g g) g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v217 : cert (boxN 327680 393216 49152 65536 32768 65536) :=
  checked (b x (a (b (p (a (b d d) d) d) g) (b x d))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v218 : cert (boxN 393216 524288 0 16384 0 16384) :=
  checked (p (a (b d g) (b x (p q q))) (a (b d (p g g)) (b x (p q (a (b d q) (b x q)))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v219 : cert (boxN 393216 458752 0 8192 16384 32768) :=
  checked (b (p g g) (p (a g (b d g)) (a g (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v220 : cert (boxN 393216 458752 8192 16384 16384 24576) :=
  checked (p (a (b q q) (b q q)) (a (b q q) (b q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v221 : cert (boxN 393216 458752 8192 16384 24576 32768) :=
  checked (p (a (b q (p q q)) (b q (p q q))) (a (b q q) (b q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v222 : cert (boxN 458752 524288 0 8192 16384 32768) :=
  checked (b (p (a d (b d q)) (a d (b d q))) (p (a g (b q q)) (a g (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v223 : cert (boxN 458752 524288 8192 16384 16384 32768) :=
  checked (b (p (a (b q q) (b q q)) (a (b q q) (b q q))) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v224 : cert (boxN 393216 524288 16384 32768 0 16384) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v225 : cert (boxN 393216 458752 16384 24576 16384 24576) :=
  checked (p (a (b q q) (b x q)) (a (b q q) (b x q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v226 : cert (boxN 393216 458752 16384 24576 24576 32768) :=
  checked (p (a (b q (p q q)) (b q q)) (a (b q q) (b q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v227 : cert (boxN 393216 458752 24576 32768 16384 32768) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v228 : cert (boxN 458752 524288 16384 24576 16384 32768) :=
  checked (b (p (a (b q q) (b x q)) (a (b q q) (b x q))) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v229 : cert (boxN 458752 524288 24576 32768 16384 32768) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v230 : cert (boxN 393216 458752 0 8192 32768 49152) :=
  checked (b (p (a g (b g q)) (a g (b q d))) (p g g)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v231 : cert (boxN 393216 458752 8192 16384 32768 49152) :=
  checked (b (p (a (b q q) (b q q)) (a (b q q) (b q q))) (p (a (b q q) (b q q)) (a g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v232 : cert (boxN 458752 524288 0 16384 32768 49152) :=
  checked (a (b (p g g) g) (b (p (a (b q q) (b q q)) (a (b q q) (b q q))) (p g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v233 : cert (boxN 393216 524288 0 16384 49152 65536) :=
  checked (p (a (b g g) (b (p (a g g) g) (p g g))) (a (b g g) (b (p g g) g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v234 : cert (boxN 393216 458752 16384 24576 32768 49152) :=
  checked (b (p (a (b q q) (b q q)) (a (b q q) (b q q))) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v235 : cert (boxN 393216 458752 24576 32768 32768 49152) :=
  checked (b (p (a (b q q) (b q q)) (a (b q q) (b q q))) (p (a (b q q) (b (p q q) (p q q))) (a q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v236 : cert (boxN 458752 524288 16384 24576 32768 49152) :=
  checked (b (p (a (b q q) (b q q)) (a (b q q) (b q q))) (p (a q q) (a q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v237 : cert (boxN 458752 524288 24576 32768 32768 49152) :=
  checked (b (p (a (b q q) (b q q)) (a (b q q) (b q q))) (p (a q q) (a q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v238 : cert (boxN 393216 524288 16384 32768 49152 65536) :=
  checked (p (a (b (p (a g g) (a q q)) (p g g)) (b (p (a q g) g) g)) (a (b (p g g) g) (b (p g g) g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v239 : cert (boxN 393216 524288 32768 65536 0 32768) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v240 : cert (boxN 393216 458752 32768 40960 32768 49152) :=
  checked (b (p (a (b q q) (b x q)) (a (b q q) (b x q))) (p (a (b q q) (b q q)) (a q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v241 : cert (boxN 393216 458752 40960 49152 32768 49152) :=
  checked (b x (p q q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v242 : cert (boxN 458752 524288 32768 49152 32768 49152) :=
  checked (a (b (p (a (b q q) (b x q)) (a (b q q) (b x q))) (p g g)) (b x q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v243 : cert (boxN 393216 524288 32768 49152 49152 65536) :=
  checked (p (a (b (p g g) g) g) (a g d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v244 : cert (boxN 393216 524288 49152 65536 32768 65536) :=
  checked (b x (p (a (b d d) d) d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v245 : cert (boxN 524288 589824 0 16384 0 16384) :=
  checked (a (b d (p g g)) (b x (p (a (b q q) (b x q)) (a (b q q) (b x q))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v246 : cert (boxN 589824 655360 0 16384 0 16384) :=
  checked (a (b q (a (b d d) (b d q))) (b x (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v247 : cert (boxN 524288 589824 0 8192 16384 32768) :=
  checked (b (p (a g (b q q)) (a g (b q q))) (p (a g (b q q)) (a g (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v248 : cert (boxN 524288 589824 8192 16384 16384 32768) :=
  checked (b (p (a (b q q) (b q q)) (a (b q q) (b q q))) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v249 : cert (boxN 589824 655360 0 8192 16384 32768) :=
  checked (b (a (b d d) (b (p q q) (p q q))) (a (b d d) (b (p q q) q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v250 : cert (boxN 589824 655360 8192 16384 16384 32768) :=
  checked (b (a (b (p q q) (p q q)) (b (p q q) (p q q))) (a (b (p q q) q) (b (p q q) q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v251 : cert (boxN 524288 655360 16384 32768 0 16384) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v252 : cert (boxN 524288 589824 16384 24576 16384 32768) :=
  checked (b (p (a (b q q) (b x q)) (a (b q q) (b x q))) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v253 : cert (boxN 524288 589824 24576 32768 16384 32768) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v254 : cert (boxN 589824 655360 16384 24576 16384 32768) :=
  checked (b (a (b (p q q) (p q q)) (b x (p q q))) (a (b (p q q) (p q q)) (b (p q q) (p q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v255 : cert (boxN 589824 655360 24576 32768 16384 32768) :=
  checked (b x (a (b (p q q) (p q q)) (b x q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v256 : cert (boxN 655360 786432 0 8192 0 16384) :=
  checked (b q (p (a (b d d) (b q (p q q))) (a (b d d) (b q (p q q))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v257 : cert (boxN 655360 786432 8192 16384 0 16384) :=
  checked (b x (p (a (b q (p q q)) (b x (p q q))) (a (b q (p q q)) (b x (p q q))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v258 : cert (boxN 655360 786432 0 8192 16384 24576) :=
  checked (p (a (b d d) (b (p q q) (p q q))) (a (b d d) (b (p q q) (p q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v259 : cert (boxN 655360 786432 0 8192 24576 32768) :=
  checked (p (a (b d d) (b q q)) (a (b d d) (b q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v260 : cert (boxN 655360 786432 8192 16384 16384 24576) :=
  checked (p (a (b (p q q) (p q q)) (b (p q q) (p q q))) (a (b (p q q) (p q q)) (b (p q q) (p q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v261 : cert (boxN 655360 786432 8192 16384 24576 32768) :=
  checked (p (a (b q q) (b (p q q) (p q q))) (a (b q q) (b (p q q) (p q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v262 : cert (boxN 655360 786432 16384 32768 0 16384) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v263 : cert (boxN 655360 786432 16384 24576 16384 24576) :=
  checked (p (a (b (p q q) (p q q)) (b x (p q q))) (a (b (p q q) (p q q)) (b x (p q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v264 : cert (boxN 655360 786432 16384 24576 24576 32768) :=
  checked (p (a (b (p q q) (p q q)) (b (p q q) (p q q))) (a (b (p q q) (p q q)) (b (p q q) (p q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v265 : cert (boxN 655360 786432 24576 32768 16384 32768) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v266 : cert (boxN 524288 589824 0 16384 32768 49152) :=
  checked (a (b (p g q) q) (b (p (a (b q q) (b q q)) (a q q)) (p g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v267 : cert (boxN 589824 655360 0 16384 32768 49152) :=
  checked (a (b (a d (b d d)) d) (b (a (b q q) q) (a d q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v268 : cert (boxN 524288 655360 0 16384 49152 65536) :=
  checked (p (a (b d d) (b g d)) (a g (b d d))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v269 : cert (boxN 524288 589824 16384 32768 32768 49152) :=
  checked (a (b (p (a q q) (a q q)) (p (a q q) (a q q))) (b (p (a q q) (a q q)) (p (a q q) g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v270 : cert (boxN 589824 655360 16384 24576 32768 49152) :=
  checked (b (a (b (p q q) (p q q)) (b (p q q) (p q q))) (a (b (p d d) d) (b (p d d) d))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v271 : cert (boxN 589824 655360 24576 32768 32768 49152) :=
  checked (b (a (b (p q q) (p q d)) q) (a (b d d) d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v272 : cert (boxN 524288 655360 16384 32768 49152 65536) :=
  checked (p (a (b (p g d) d) g) (a (b g d) d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v273 : cert (boxN 655360 786432 0 16384 32768 49152) :=
  checked (a (b (p q q) d) (b (p (a q (b (p q q) (p d d))) (a q (b (p q q) d))) (p (a d d) (a d d)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v274 : cert (boxN 655360 786432 0 16384 49152 65536) :=
  checked (a (b d d) (b (p d d) d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v275 : cert (boxN 655360 786432 16384 24576 32768 40960) :=
  checked (p (a (b (p q q) (p d d)) (b (p q q) (p d d))) (a (b (p q q) d) (b (p q d) d))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v276 : cert (boxN 655360 786432 16384 24576 40960 49152) :=
  checked (p (a d d) (a d d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v277 : cert (boxN 655360 786432 24576 32768 32768 49152) :=
  checked (b (p (a q q) (a q q)) (p g d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v278 : cert (boxN 655360 786432 16384 32768 49152 65536) :=
  checked (a (b (p d d) d) d) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v279 : cert (boxN 524288 786432 32768 65536 0 32768) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v280 : cert (boxN 524288 655360 32768 65536 32768 65536) :=
  checked (a (b (p (a (b (p q q) (p q d)) (b x d)) (a (b q d) (b x d))) (p g d)) (b x d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v281 : cert (boxN 655360 786432 32768 65536 32768 65536) :=
  checked (a (b (a (b (p q d) d) (b x d)) d) (b x d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v282 : cert (boxN 786432 917504 0 8192 0 8192) :=
  checked (p q (a (b d d) (b x q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v283 : cert (boxN 786432 851968 0 8192 8192 16384) :=
  checked (a (b d (p d d)) (b q (p q (a (b d d) (b q q))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v284 : cert (boxN 851968 917504 0 8192 8192 16384) :=
  checked (a (b q (p g g)) (b q (p (a (b d d) (b q q)) (a (b q q) (b q q))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v285 : cert (boxN 786432 917504 8192 16384 0 8192) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v286 : cert (boxN 786432 851968 8192 16384 8192 16384) :=
  checked (a (b q (p q (a (b q q) (b q q)))) (b x (p q (a (b q q) (b x q))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v287 : cert (boxN 851968 917504 8192 12288 8192 16384) :=
  checked (b q (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v288 : cert (boxN 851968 917504 12288 16384 8192 16384) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v289 : cert (boxN 917504 1048576 0 8192 0 8192) :=
  checked (p (a (b d d) (b x q)) (a (b d d) (b x q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v290 : cert (boxN 917504 983040 0 8192 8192 16384) :=
  checked (a (b (p q q) (p g g)) (b (p q q) (p (a (b q q) (b q q)) (a (b q q) (b q q))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v291 : cert (boxN 983040 1048576 0 4096 8192 16384) :=
  checked (b (p g g) (p (a d (b d d)) (a d (b d d)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v292 : cert (boxN 983040 1048576 4096 8192 8192 16384) :=
  checked (b (p (a (b d q) (b q q)) (a (b q q) (b q q))) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v293 : cert (boxN 917504 1048576 8192 16384 0 8192) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v294 : cert (boxN 917504 983040 8192 12288 8192 16384) :=
  checked (b (p q q) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v295 : cert (boxN 917504 983040 12288 16384 8192 16384) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v296 : cert (boxN 983040 1048576 8192 12288 8192 16384) :=
  checked (b (p (a (b q q) (b x q)) (a (b q q) (b x q))) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v297 : cert (boxN 983040 1048576 12288 16384 8192 16384) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v298 : cert (boxN 786432 917504 0 8192 16384 24576) :=
  checked (p (a (b (p d d) d) (b (p q q) q)) (a (b (p d q) d) (b (p q q) q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v299 : cert (boxN 786432 917504 0 8192 24576 32768) :=
  checked (p (a g (b q q)) (a d q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v300 : cert (boxN 786432 851968 8192 16384 16384 24576) :=
  checked (a (b (p q q) q) (b (p q (a q q)) (p q (a q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v301 : cert (boxN 851968 917504 8192 16384 16384 24576) :=
  checked (a (b (p q q) q) (b (p (a q q) (a q q)) (p (a q q) (a q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v302 : cert (boxN 786432 851968 8192 16384 24576 32768) :=
  checked (a (b q q) (b (p q (a q q)) (p q (a q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v303 : cert (boxN 851968 917504 8192 16384 24576 32768) :=
  checked (a q (b (p (a q q) (a q q)) (p (a q q) (a d d)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v304 : cert (boxN 917504 1048576 0 8192 16384 32768) :=
  checked (b (p (a (b (p q q) d) (b (p q q) q)) (a (b (p q q) d) (b (p q q) q))) (p (a d q) (a d q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v305 : cert (boxN 917504 983040 8192 16384 16384 24576) :=
  checked (a (b (p q q) (p q q)) (b (p (a q q) (a q q)) (p (a q q) (a q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v306 : cert (boxN 983040 1048576 8192 16384 16384 24576) :=
  checked (a (b (p (a q q) (a q q)) (p (a q q) (a q q))) (b (p (a q q) (a q q)) (p (a q q) (a q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v307 : cert (boxN 917504 983040 8192 16384 24576 32768) :=
  checked (a (b (p q q) (p q q)) (b (p (a q q) (a q q)) (p (a d d) (a d d)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v308 : cert (boxN 983040 1048576 8192 16384 24576 32768) :=
  checked (a (b (p (a q q) (a q q)) (p g d)) (b (p (a q q) (a q q)) (p g g))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v309 : cert (boxN 786432 1048576 16384 32768 0 16384) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v310 : cert (boxN 786432 917504 16384 24576 16384 24576) :=
  checked (p (a (b (p q q) (p q q)) (b x q)) (a (b (p q q) (p q q)) (b x q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v311 : cert (boxN 786432 917504 16384 24576 24576 32768) :=
  checked (p (a (b (p q q) (p q q)) (b q q)) (a (b (p q q) (p q q)) q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v312 : cert (boxN 786432 917504 24576 32768 16384 32768) :=
  checked (b x (p (a (b q q) (b x d)) q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v313 : cert (boxN 917504 1048576 16384 24576 16384 24576) :=
  checked (p (a (b (p q q) (p q q)) (b x q)) (a (b (p q q) (p q q)) (b x q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v314 : cert (boxN 917504 1048576 16384 24576 24576 32768) :=
  checked (p (a (b (p q q) (p q q)) q) (a (b (p q q) (p d d)) q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v315 : cert (boxN 917504 1048576 24576 32768 16384 32768) :=
  checked (b x (p q q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v316 : cert (boxN 786432 917504 0 16384 32768 49152) :=
  checked (a (b (p q g) d) (b (p (a q (b (p q d) d)) (a q (b (p d d) d))) (p (a d d) (a d d)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v317 : cert (boxN 917504 1048576 0 16384 32768 49152) :=
  checked (a (b (p g g) d) (b (p (a d (b d d)) (a d d)) (p d d))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v318 : cert (boxN 786432 1048576 0 16384 49152 65536) :=
  checked (p (a d d) (a d d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v319 : cert (boxN 786432 917504 16384 32768 32768 49152) :=
  checked (a (b (p (a (b (p q d) d) q) (a (b d d) d)) (p (a d d) d)) (b (p (a d d) d) d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v320 : cert (boxN 917504 1048576 16384 32768 32768 49152) :=
  checked (a (b (p (a d d) (a d d)) d) (b d d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v321 : cert (boxN 786432 1048576 16384 32768 49152 65536) :=
  checked (p (a d d) (a d d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v322 : cert (boxN 786432 1048576 32768 65536 0 65536) :=
  checked (b x (a (b (p (a (b d d) d) d) d) (b x d))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v323 : cert (boxN 1048576 1196032 0 8192 0 8192) :=
  checked (p (a (b d q) (b x q)) (a (b d q) (b x q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v324 : cert (boxN 1048576 1122304 0 4096 8192 16384) :=
  checked (b (p (a d (b d d)) (a d (b d d))) (p (a d (b d d)) (a d (b d d)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v325 : cert (boxN 1048576 1122304 4096 8192 8192 16384) :=
  checked (b (p (a (b q q) (b q q)) (a (b q q) (b q q))) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v326 : cert (boxN 1122304 1196032 0 4096 8192 16384) :=
  checked (b (p (a d (b d d)) (a d (b d d))) (p (a d (b d d)) (a d (b d d)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v327 : cert (boxN 1122304 1196032 4096 8192 8192 16384) :=
  checked (b (p (a (b q q) (b q q)) (a (b q q) (b q q))) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v328 : cert (boxN 1048576 1196032 8192 16384 0 8192) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v329 : cert (boxN 1048576 1122304 8192 12288 8192 16384) :=
  checked (b (p (a (b q q) (b x q)) (a (b q q) (b x q))) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v330 : cert (boxN 1048576 1122304 12288 16384 8192 16384) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v331 : cert (boxN 1122304 1196032 8192 12288 8192 16384) :=
  checked (b (p (a (b q q) (b x q)) (a (b q q) (b x q))) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v332 : cert (boxN 1122304 1196032 12288 16384 8192 16384) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v333 : cert (boxN 1196032 1343488 0 8192 0 8192) :=
  checked (a (b d (p (a d (b d d)) (a d (b d q)))) (b x (p (a (b q q) (b x q)) (a (b q q) (b x q))))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v334 : cert (boxN 1196032 1343488 0 4096 8192 16384) :=
  checked (b (p (a d (b q q)) (a (b d d) (b q q))) (p (a d (b q d)) (a d (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v335 : cert (boxN 1196032 1343488 4096 8192 8192 16384) :=
  checked (b (p (a (b q q) (b q q)) (a (b q q) (b q q))) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v336 : cert (boxN 1196032 1343488 8192 16384 0 8192) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v337 : cert (boxN 1196032 1343488 8192 12288 8192 16384) :=
  checked (b (p (a (b q q) (b x q)) (a (b q q) (b x q))) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v338 : cert (boxN 1196032 1343488 12288 16384 8192 16384) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v339 : cert (boxN 1048576 1196032 0 8192 16384 32768) :=
  checked (b (p (a (b (p q q) d) (b (p q q) q)) (a (b q d) (b q q))) (p (a d q) (a d q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v340 : cert (boxN 1048576 1122304 8192 16384 16384 24576) :=
  checked (a (b (p (a q q) (a q q)) (p (a q q) (a q q))) (b (p (a q q) (a q q)) (p (a q q) (a q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v341 : cert (boxN 1122304 1196032 8192 16384 16384 24576) :=
  checked (a (b (p (a q q) (a q q)) (p (a q q) (a q q))) (b (p (a q q) (a q q)) (p (a q q) (a q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v342 : cert (boxN 1048576 1122304 8192 16384 24576 32768) :=
  checked (a (b (p (a q q) (a d q)) (p d d)) (b (p (a q q) (a q d)) (p d d))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v343 : cert (boxN 1122304 1196032 8192 16384 24576 32768) :=
  checked (a (b (p (a d d) (a d d)) d) (b (p (a d d) (a d d)) d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v344 : cert (boxN 1196032 1343488 0 8192 16384 24576) :=
  checked (a (b (p q q) q) (b (p (a q q) (a q q)) (p (a q q) (a d q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v345 : cert (boxN 1196032 1343488 0 8192 24576 32768) :=
  checked (a d (b (p (a d d) (a d d)) d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v346 : cert (boxN 1196032 1343488 8192 16384 16384 24576) :=
  checked (a (b (p (a q q) (a q q)) (p (a q q) (a q q))) (b (p (a q q) (a q q)) (p (a q q) (a q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v347 : cert (boxN 1196032 1343488 8192 16384 24576 32768) :=
  checked (a (b (p (a d d) (a d d)) (p d d)) (b (p (a d d) (a d d)) (p d d))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v348 : cert (boxN 1048576 1343488 16384 32768 0 16384) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v349 : cert (boxN 1048576 1196032 16384 24576 16384 32768) :=
  checked (b (p (a (b (p q q) (p q q)) (b x q)) (a (b q q) (b x q))) (p (a (b (p q q) d) q) (a q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v350 : cert (boxN 1048576 1196032 24576 32768 16384 32768) :=
  checked (b x q) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v351 : cert (boxN 1196032 1343488 16384 32768 16384 32768) :=
  checked (a (b (a (b (p q q) (p q q)) (b x q)) (a (b (p d d) d) q)) (b x d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v352 : cert (boxN 1343488 1490944 0 4096 0 8192) :=
  checked (b q (p (a d (b d q)) (a (b d d) (b d q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v353 : cert (boxN 1343488 1490944 4096 8192 0 8192) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v354 : cert (boxN 1490944 1638400 0 4096 0 8192) :=
  checked (b q (p (a (b d d) (b q q)) (a (b d d) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v355 : cert (boxN 1490944 1638400 4096 8192 0 8192) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v356 : cert (boxN 1343488 1490944 0 4096 8192 16384) :=
  checked (b (p (a (b d d) (b q q)) (a (b d d) (b q q))) (p (a d (b q q)) (a d (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v357 : cert (boxN 1343488 1490944 4096 8192 8192 16384) :=
  checked (b (p (a (b q q) (b q q)) (a (b q q) (b q q))) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v358 : cert (boxN 1490944 1638400 0 4096 8192 16384) :=
  checked (b (p (a (b d d) (b q q)) (a (b d d) (b q q))) (p (a d (b q q)) (a d (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v359 : cert (boxN 1490944 1638400 4096 8192 8192 16384) :=
  checked (b (p (a (b q q) (b q q)) (a (b q q) (b q q))) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v360 : cert (boxN 1343488 1638400 8192 16384 0 8192) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v361 : cert (boxN 1343488 1490944 8192 12288 8192 16384) :=
  checked (b (p (a (b q q) (b x q)) (a (b q q) (b x q))) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v362 : cert (boxN 1343488 1490944 12288 16384 8192 16384) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v363 : cert (boxN 1490944 1638400 8192 12288 8192 16384) :=
  checked (b (p (a (b q q) (b x q)) (a (b q q) (b x q))) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v364 : cert (boxN 1490944 1638400 12288 16384 8192 16384) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v365 : cert (boxN 1343488 1490944 0 8192 16384 24576) :=
  checked (a (b q q) (b (p (a q q) (a q q)) (p (a d q) (a d q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v366 : cert (boxN 1490944 1638400 0 8192 16384 24576) :=
  checked (a (b q d) (b (p (a q q) (a q q)) (p (a d q) (a d d)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v367 : cert (boxN 1343488 1638400 0 8192 24576 32768) :=
  checked (p (a d (b (p (a d d) d) d)) (a d (b (p d d) d))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v368 : cert (boxN 1343488 1490944 8192 16384 16384 24576) :=
  checked (a (b (p (a q q) (a q q)) (p (a q q) (a q q))) (b (p (a q q) (a q q)) (p (a q q) (a q d)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v369 : cert (boxN 1490944 1638400 8192 16384 16384 24576) :=
  checked (a (b (p (a q q) (a q q)) (p (a q q) (a q d))) (b (p (a q q) (a q q)) (p (a d d) (a d d)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v370 : cert (boxN 1343488 1638400 8192 16384 24576 32768) :=
  checked (p (a (b (p (a d d) (a d d)) d) (b (p d d) d)) (a (b (p d d) d) (b d d))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v371 : cert (boxN 1343488 1638400 16384 32768 0 32768) :=
  checked (b x (a (b (p (a (b q q) (b x d)) (a (b q d) (b x d))) (p (a d d) d)) (b x d))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v372 : cert (boxN 1048576 1343488 0 16384 32768 49152) :=
  checked (p (a (b (p g g) d) (b (p (a d d) (a d d)) (p d d))) (a (b (a d d) d) (b (a d d) (a d d)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v373 : cert (boxN 1048576 1343488 0 16384 49152 65536) :=
  checked (p (a d d) (a d d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v374 : cert (boxN 1048576 1343488 16384 32768 32768 65536) :=
  checked (b (p (a (b (p (a d d) d) d) d) (a (b d d) d)) (p (a d d) (a d d))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v375 : cert (boxN 1343488 1638400 0 16384 32768 49152) :=
  checked (a (b (p (a d d) (a d d)) (p d (a d d))) (b (p (a d d) (a d d)) (p (a d d) (a d d)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v376 : cert (boxN 1343488 1638400 0 16384 49152 65536) :=
  checked (a d (b (p d d) d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v377 : cert (boxN 1343488 1638400 16384 32768 32768 65536) :=
  checked (b (a d d) (a d d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v378 : cert (boxN 1048576 1638400 32768 65536 0 65536) :=
  checked (b x (p (a d d) d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v379 : cert (boxN 1638400 1785856 0 4096 0 8192) :=
  checked (b q (p (a (b d d) (b q q)) (a (b d d) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v380 : cert (boxN 1638400 1785856 4096 8192 0 8192) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v381 : cert (boxN 1785856 1933312 0 4096 0 8192) :=
  checked (b q (p (a (b d d) (b q q)) (a (b d q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v382 : cert (boxN 1785856 1933312 4096 8192 0 8192) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v383 : cert (boxN 1638400 1785856 0 4096 8192 16384) :=
  checked (b (p (a (b d d) (b q q)) (a (b d d) (b q q))) (p q q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v384 : cert (boxN 1638400 1785856 4096 8192 8192 16384) :=
  checked (b (p (a (b q q) (b q q)) (a (b q q) (b q q))) (p (a q q) (a q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v385 : cert (boxN 1785856 1933312 0 4096 8192 16384) :=
  checked (b (p (a (b d d) (b q q)) (a (b d d) (b q q))) (p q q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v386 : cert (boxN 1785856 1933312 4096 8192 8192 16384) :=
  checked (b (p (a (b q q) (b q q)) (a (b q q) (b q q))) (p (a q q) (a q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v387 : cert (boxN 1638400 1933312 8192 16384 0 8192) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v388 : cert (boxN 1638400 1785856 8192 16384 8192 16384) :=
  checked (a (b (p (a (b q q) (b x q)) (a (b q q) (b x q))) (p (a q q) (a q q))) (b x (p q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v389 : cert (boxN 1785856 1933312 8192 16384 8192 16384) :=
  checked (a (b (p (a (b q q) (b x q)) (a (b q q) (b x q))) (p (a q q) (a q q))) (b x (p q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v390 : cert (boxN 1933312 2080768 0 4096 0 8192) :=
  checked (b (p (a (b d d) (b x q)) (a (b d d) (b x q))) (p (a (b d q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v391 : cert (boxN 1933312 2080768 4096 8192 0 8192) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v392 : cert (boxN 2080768 2228224 0 4096 0 8192) :=
  checked (b (p (a (b d d) (b x q)) (a (b d d) (b x q))) (p (a (b q q) (b q q)) (a (b q q) (b q q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v393 : cert (boxN 2080768 2228224 4096 8192 0 8192) :=
  checked (b x (p (a (b q q) (b x q)) (a (b q q) (b x q)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v394 : cert (boxN 1933312 2080768 0 4096 8192 16384) :=
  checked (b (p (a (b q d) (b q q)) (a (b q d) (b q q))) (p (a d q) (a d q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v395 : cert (boxN 1933312 2080768 4096 8192 8192 16384) :=
  checked (b (p (a (b q q) (b q q)) (a (b q q) (b q q))) (p (a q q) (a q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v396 : cert (boxN 2080768 2228224 0 4096 8192 16384) :=
  checked (b (p (a (b q d) (b q q)) (a (b q d) (b q q))) (p (a d q) (a d q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v397 : cert (boxN 2080768 2228224 4096 8192 8192 16384) :=
  checked (b (p (a (b q q) (b q q)) (a (b q q) (b q q))) (p (a q q) (a q q))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v398 : cert (boxN 1933312 2228224 8192 16384 0 8192) :=
  checked x (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v399 : cert (boxN 1933312 2080768 8192 16384 8192 16384) :=
  checked (a (b (p (a (b q q) (b x q)) (a (b q q) (b x q))) (p (a q q) (a q q))) (b x q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v400 : cert (boxN 2080768 2228224 8192 16384 8192 16384) :=
  checked (a (b (p (a (b q q) (b x q)) (a (b q q) (b x q))) (p (a q q) (a q q))) (b x q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v401 : cert (boxN 1638400 1785856 0 8192 16384 24576) :=
  checked (a q (b (p (a q q) (a q q)) (p (a d d) (a d d)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v402 : cert (boxN 1785856 1933312 0 8192 16384 24576) :=
  checked (a q (b (p (a q q) (a q q)) (p (a d d) (a d d)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v403 : cert (boxN 1638400 1933312 0 8192 24576 32768) :=
  checked (p (a d (b d d)) (a d (b d d))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v404 : cert (boxN 1638400 1785856 8192 16384 16384 24576) :=
  checked (a (b (p (a q q) (a q q)) (p (a d d) (a d d))) (b (p q q) (p d d))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v405 : cert (boxN 1785856 1933312 8192 16384 16384 24576) :=
  checked (a (b (p (a q q) (a q q)) (p (a d d) (a d d))) (b (p q q) d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v406 : cert (boxN 1638400 1933312 8192 16384 24576 32768) :=
  checked (p (a (b d d) d) (a d d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v407 : cert (boxN 1933312 2080768 0 8192 16384 24576) :=
  checked (a (b (p (a d d) (a d d)) d) (b (p (a q q) (a q q)) (p (a d d) (a d d)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v408 : cert (boxN 2080768 2228224 0 8192 16384 24576) :=
  checked (a (b (p (a d d) (a d d)) d) (b (p (a q q) (a q q)) (p (a d d) (a d d)))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v409 : cert (boxN 1933312 2228224 0 8192 24576 32768) :=
  checked (p (a d d) (a d d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v410 : cert (boxN 1933312 2228224 8192 16384 16384 24576) :=
  checked (p (a (b (p (a q q) (a q d)) (p (a d d) d)) q) (a (b (p (a q d) (a d d)) d) q)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v411 : cert (boxN 1933312 2228224 8192 16384 24576 32768) :=
  checked (p (a d d) (a d d)) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v412 : cert (boxN 1638400 2228224 16384 32768 0 32768) :=
  checked (b x (p (a (b (p q q) d) (b x d)) (a (b q d) d))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v413 : cert (boxN 1638400 1933312 0 16384 32768 49152) :=
  checked (a (b (p (a d d) (a d d)) (p (a d d) (a d d))) (b (p (a d d) (a d d)) (p d d))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v414 : cert (boxN 1933312 2228224 0 16384 32768 49152) :=
  checked (a (b (p (a d d) (a d d)) (p (a d d) (a d d))) (b (p (a d d) (a d d)) (p d d))) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v415 : cert (boxN 1638400 1933312 0 16384 49152 65536) :=
  checked (a (b (p (a d d) (a d d)) (p d (a d d))) d) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v416 : cert (boxN 1933312 2228224 0 16384 49152 65536) :=
  checked (a (b (p (a d d) (a d d)) (p (a d d) (a d d))) d) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v417 : cert (boxN 1638400 2228224 16384 32768 32768 65536) :=
  checked (b (p (a d d) d) d) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private def v418 : cert (boxN 1638400 2228224 32768 65536 0 65536) :=
  checked (b x d) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
theorem gradient_root_cover : cert root :=
  (CoverBy.cut .p 41505174165846491136 (midJoin .a (midJoin .b (midJoin .a v0 (midJoin .b v1 (midJoin .a v2 (midJoin .b v3 (midJoin .p v4 v5))))) (midJoin .a (midJoin .b (midJoin .a v6 v7) (midJoin .a (midJoin .b (midJoin .p v8 v9) (midJoin .p (midJoin .a (midJoin .b v10 (midJoin .p (midJoin .a (midJoin .b v11 v12) v13) (midJoin .a (midJoin .b v14 (midJoin .a (midJoin .b v15 v16) v17)) v18))) v19) (midJoin .a (midJoin .b v20 (midJoin .a (midJoin .b v21 (midJoin .p (midJoin .a (midJoin .b v22 (midJoin .p v23 (midJoin .a (midJoin .b v24 v25) v26))) v27) (midJoin .a (midJoin .b v28 (midJoin .p (midJoin .a (midJoin .b v29 (midJoin .p v30 (midJoin .a (midJoin .b v31 v32) v33))) v34) (midJoin .a (midJoin .b v35 (midJoin .p (midJoin .a (midJoin .b v36 (midJoin .p v37 v38)) v39) (midJoin .a (midJoin .b v40 (midJoin .p (midJoin .a (midJoin .b v41 v42) v43) (midJoin .a (midJoin .b v44 (midJoin .p v45 (midJoin .a (midJoin .b v46 v47) v48))) v49))) v50))) v51))) v52))) v53)) v54))) (midJoin .b (midJoin .p v55 v56) v57))) (midJoin .b (midJoin .a (midJoin .b v58 (midJoin .p v59 v60)) (midJoin .b (midJoin .p v61 (midJoin .a v62 v63)) v64)) (midJoin .a (midJoin .b v65 v66) v67)))) (midJoin .b v68 (midJoin .a (midJoin .b (midJoin .a (midJoin .b (midJoin .p (midJoin .a v69 v70) v71) v72) (midJoin .b v73 v74)) v75) v76))) (CoverBy.cut .p 43811017175060185088 (midJoin .a (midJoin .b (midJoin .a v77 (midJoin .b v78 (midJoin .a v79 v80))) (midJoin .a (midJoin .b (midJoin .a v81 (midJoin .b v82 (midJoin .a v83 (midJoin .b v84 v85)))) (midJoin .a (midJoin .b (midJoin .a v86 v87) (midJoin .a (midJoin .b v88 (midJoin .a (midJoin .b v89 (midJoin .p (midJoin .a (midJoin .b v90 (midJoin .p (midJoin .a (midJoin .b v91 (midJoin .p (midJoin .a (midJoin .b v92 (midJoin .p (midJoin .a (midJoin .b v93 (midJoin .p (midJoin .a (midJoin .b v94 (midJoin .p v95 (midJoin .a (midJoin .b v96 v97) v98))) v99) (midJoin .a (midJoin .b v100 (midJoin .p (midJoin .a (midJoin .b v101 (midJoin .p v102 (midJoin .a (midJoin .b v103 v104) v105))) v106) (midJoin .a (midJoin .b v107 (midJoin .p (midJoin .a (midJoin .b v108 (midJoin .p v109 (midJoin .a (midJoin .b v110 v111) v112))) v113) (midJoin .a (midJoin .b v114 (midJoin .p (midJoin .a (midJoin .b v115 (midJoin .p v116 (midJoin .a (midJoin .b v117 v118) v119))) v120) (midJoin .a (midJoin .b v121 (midJoin .p (midJoin .a (midJoin .b v122 (midJoin .p v123 v124)) v125) v126)) v127))) v128))) v129))) v130))) v131) v132)) v133) v134)) v135) v136)) v137) v138)) v139)) v140)) (midJoin .b (midJoin .a v141 (midJoin .b v142 v143)) (midJoin .a v144 v145)))) (midJoin .b (midJoin .a (midJoin .b (midJoin .a (midJoin .b v146 v147) (midJoin .b v148 v149)) (midJoin .a (midJoin .b (midJoin .a v150 (midJoin .b v151 v152)) (midJoin .a v153 (midJoin .b v154 v155))) (midJoin .b (midJoin .a (midJoin .b v156 v157) v158) (midJoin .a (midJoin .b v159 v160) (midJoin .b v161 v162))))) (midJoin .b v163 v164)) (midJoin .a (midJoin .b (midJoin .a (midJoin .b v165 v166) v167) v168) (midJoin .b (midJoin .a v169 v170) v171))))) (midJoin .b v172 (midJoin .a (midJoin .b v173 v174) v175))) (CoverBy.cut .p 46116860184273879040 (midJoin .a (midJoin .b (midJoin .a v176 v177) (midJoin .a (midJoin .b (midJoin .a v178 (midJoin .b v179 (midJoin .a v180 v181))) (midJoin .a v182 v183)) (midJoin .b (midJoin .a v184 v185) (midJoin .a v186 v187)))) (midJoin .b v188 (midJoin .a (midJoin .b v189 v190) v191))) (CoverBy.cut .p 55340232221128654848 (midJoin .a (midJoin .b (midJoin .a (midJoin .b v192 (midJoin .a v193 (midJoin .b v194 v195))) (midJoin .b v196 (midJoin .a (midJoin .b v197 v198) v199))) (midJoin .a (midJoin .b (midJoin .a v200 (midJoin .b v201 v202)) (midJoin .a v203 v204)) (midJoin .b (midJoin .a (midJoin .b v205 v206) (midJoin .b v207 v208)) (midJoin .a (midJoin .b v209 v210) v211)))) (midJoin .b v212 (midJoin .a (midJoin .b (midJoin .a (midJoin .b v213 v214) v215) v216) v217))) (CoverBy.cut .p 73786976294838206464 (midJoin .a (midJoin .b (midJoin .a (midJoin .b v218 (midJoin .p (midJoin .a v219 (midJoin .b v220 v221)) (midJoin .a v222 v223))) (midJoin .b v224 (midJoin .p (midJoin .a (midJoin .b v225 v226) v227) (midJoin .a v228 v229)))) (midJoin .a (midJoin .b (midJoin .p (midJoin .a v230 v231) v232) v233) (midJoin .b (midJoin .p (midJoin .a v234 v235) (midJoin .a v236 v237)) v238))) (midJoin .b v239 (midJoin .a (midJoin .b (midJoin .p (midJoin .a v240 v241) v242) v243) v244))) (CoverBy.cut .p 147573952589676412928 (midJoin .p (midJoin .a (midJoin .b (midJoin .p (midJoin .a (midJoin .b (midJoin .p v245 v246) (midJoin .p (midJoin .a v247 v248) (midJoin .a v249 v250))) (midJoin .b v251 (midJoin .p (midJoin .a v252 v253) (midJoin .a v254 v255)))) (midJoin .a (midJoin .b (midJoin .a v256 v257) (midJoin .a (midJoin .b v258 v259) (midJoin .b v260 v261))) (midJoin .b v262 (midJoin .a (midJoin .b v263 v264) v265)))) (midJoin .p (midJoin .a (midJoin .b (midJoin .p v266 v267) v268) (midJoin .b (midJoin .p v269 (midJoin .a v270 v271)) v272)) (midJoin .a (midJoin .b v273 v274) (midJoin .b (midJoin .a (midJoin .b v275 v276) v277) v278)))) (midJoin .b v279 (midJoin .p v280 v281))) (midJoin .a (midJoin .b (midJoin .a (midJoin .b (midJoin .p (midJoin .a (midJoin .b v282 (midJoin .p v283 v284)) (midJoin .b v285 (midJoin .p v286 (midJoin .a v287 v288)))) (midJoin .a (midJoin .b v289 (midJoin .p v290 (midJoin .a v291 v292))) (midJoin .b v293 (midJoin .p (midJoin .a v294 v295) (midJoin .a v296 v297))))) (midJoin .p (midJoin .a (midJoin .b v298 v299) (midJoin .b (midJoin .p v300 v301) (midJoin .p v302 v303))) (midJoin .a v304 (midJoin .b (midJoin .p v305 v306) (midJoin .p v307 v308))))) (midJoin .b v309 (midJoin .p (midJoin .a (midJoin .b v310 v311) v312) (midJoin .a (midJoin .b v313 v314) v315)))) (midJoin .a (midJoin .b (midJoin .p v316 v317) v318) (midJoin .b (midJoin .p v319 v320) v321))) v322)) (midJoin .p (midJoin .a (midJoin .b (midJoin .p (midJoin .a (midJoin .b (midJoin .p (midJoin .a (midJoin .b v323 (midJoin .p (midJoin .a v324 v325) (midJoin .a v326 v327))) (midJoin .b v328 (midJoin .p (midJoin .a v329 v330) (midJoin .a v331 v332)))) (midJoin .a (midJoin .b v333 (midJoin .a v334 v335)) (midJoin .b v336 (midJoin .a v337 v338)))) (midJoin .p (midJoin .a v339 (midJoin .b (midJoin .p v340 v341) (midJoin .p v342 v343))) (midJoin .a (midJoin .b v344 v345) (midJoin .b v346 v347)))) (midJoin .b v348 (midJoin .p (midJoin .a v349 v350) v351))) (midJoin .a (midJoin .b (midJoin .a (midJoin .b (midJoin .p (midJoin .a v352 v353) (midJoin .a v354 v355)) (midJoin .p (midJoin .a v356 v357) (midJoin .a v358 v359))) (midJoin .b v360 (midJoin .p (midJoin .a v361 v362) (midJoin .a v363 v364)))) (midJoin .a (midJoin .b (midJoin .p v365 v366) v367) (midJoin .b (midJoin .p v368 v369) v370))) v371)) (midJoin .p (midJoin .a (midJoin .b v372 v373) v374) (midJoin .a (midJoin .b v375 v376) v377))) v378) (midJoin .a (midJoin .b (midJoin .a (midJoin .b (midJoin .p (midJoin .a (midJoin .b (midJoin .p (midJoin .a v379 v380) (midJoin .a v381 v382)) (midJoin .p (midJoin .a v383 v384) (midJoin .a v385 v386))) (midJoin .b v387 (midJoin .p v388 v389))) (midJoin .a (midJoin .b (midJoin .p (midJoin .a v390 v391) (midJoin .a v392 v393)) (midJoin .p (midJoin .a v394 v395) (midJoin .a v396 v397))) (midJoin .b v398 (midJoin .p v399 v400)))) (midJoin .p (midJoin .a (midJoin .b (midJoin .p v401 v402) v403) (midJoin .b (midJoin .p v404 v405) v406)) (midJoin .a (midJoin .b (midJoin .p v407 v408) v409) (midJoin .b v410 v411)))) v412) (midJoin .a (midJoin .b (midJoin .p v413 v414) (midJoin .p v415 v416)) v417)) v418))))))))
end DyadicCertificate.ExactBoxes.GradCache
end

theorem OMA.solution : type_of% @OMA.S_mo_385193.main :=
  OMA.S_mo_385193.main_of_gradient_cover DyadicCertificate.ExactBoxes.GradCache.gradient_root_cover
