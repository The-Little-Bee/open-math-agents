import OMAReductions.R_oeis_a057905_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @The-Little-Bee with Codex.
-- Apply the sum-of-two-squares theorem to two pairs with the same centre.
-- The explicit subfamily below certifies the size of this sufficient case.
namespace CubeDisk

private theorem symmetric_pair (t x : ℕ) (hx : x ≤ t) :
    (t+x)^3 + (t-x)^3 = 2*t^3 + 6*t*x^2 := by
  let a := t-x
  have ha : a+x = t := by unfold a; omega
  change (t+x)^3 + a^3 = 2*t^3 + 6*t*x^2
  rw [← ha]
  ring

-- Fermat's two-square criterion gives a point strictly inside the disk.
-- Both symmetric pairs then have positive lower endpoints.
theorem disk (n t R : ℕ) (ht : 0 < t) (hr : R < t^2)
    (hf : ∀ q ∈ R.primeFactors, q % 4 = 3 → Even (padicValNat q R))
    (he : n = 4*t^3 + 6*t*R) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a^3+b^3+c^3+d^3 = n := by
  obtain ⟨x, y, hs⟩ := Nat.eq_sq_add_sq_iff.mpr hf
  have hx : x < t := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hy : y < t := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  refine ⟨t+x, t-x, t+y, t-y, Nat.add_pos_left ht _, by omega,
    Nat.add_pos_left ht _, by omega, ?_⟩
  rw [add_assoc (_ + _) _ _, symmetric_pair t x hx.le, symmetric_pair t y hy.le, he, hs]
  ring

-- A concrete lower bound on the number of distinct targets in the finite
-- band covered by this test alone. No disjointness from scaling is assumed.
-- Take t = 12400, 12404, ..., 24396. In the first 1500 rows x ranges
-- from 98 to 313. In the next 1500 it ranges from 98 to 381. Each y is
-- in [0,14]. Thus R < 8t, which separates successive centers, and
-- y^2 < 2x+1, which separates successive x at the same center.
private abbrev Index := Fin 1500 × Fin 500 × Fin 15

private def center (i : Index) : ℕ :=
  (if i.2.1.val < 216 then 12400 else 18400) + 4*i.1.val

private def coord (i : Index) : ℕ :=
  98 + (if i.2.1.val < 216 then i.2.1.val else i.2.1.val-216)

private def radiusSq (i : Index) : ℕ := coord i ^ 2 + i.2.2.val ^ 2
private def target (i : Index) : ℕ := 4 * center i ^ 3 + 6 * center i * radiusSq i

private theorem center_bounds (i : Index) :
    12400 ≤ center i ∧ center i ≤ 24396 ∧ center i % 4 = 0 := by
  unfold center
  split <;> omega

private theorem radius_bounds (i : Index) :
    coord i ^ 2 ≤ radiusSq i ∧ radiusSq i < (coord i + 1)^2 ∧
    radiusSq i < 8 * center i := by
  have y : i.2.2.val ^ 2 ≤ 14^2 := Nat.pow_le_pow_left (by omega) 2
  have x : 98 ≤ coord i := by unfold coord; omega
  unfold radiusSq
  refine ⟨by omega, by nlinarith only [x,y], ?_⟩
  by_cases h : i.2.1.val < 216
  · have ht : 12400 ≤ center i := (center_bounds i).1
    have hx : coord i ≤ 313 := by rw [coord, if_pos h]; omega
    have := Nat.pow_le_pow_left hx 2
    omega
  · have ht : 18400 ≤ center i := by rw [center, if_neg h]; omega
    have hx : coord i ≤ 381 := by rw [coord, if_neg h]; omega
    have := Nat.pow_le_pow_left hx 2
    omega

private theorem target_bounds (i : Index) :
    4 * center i ^ 3 ≤ target i ∧ target i < 4 * (center i + 4)^3 := by
  have h := (radius_bounds i).2.2
  have ht := (center_bounds i).1
  have hm := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < center i)
  unfold target
  exact ⟨by omega, by nlinarith only [hm]⟩

private theorem target_injective : Function.Injective target := by
  have step (i j : Index) (h : center i < center j) : target i < target j := by
    have hi := (center_bounds i).2.2
    have hj := (center_bounds j).2.2
    have gap : center i + 4 ≤ center j := by omega
    exact (target_bounds i).2.trans_le
      ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left gap 3)).trans (target_bounds j).1)
  have jump (i j : Index) (h : coord i < coord j) : radiusSq i < radiusSq j :=
    (radius_bounds i).2.1.trans_le
      ((Nat.pow_le_pow_left h 2).trans (radius_bounds j).1)
  intro i j eq
  have ht : center i = center j := by
    rcases lt_trichotomy (center i) (center j) with lt | e | gt
    · exact False.elim ((step i j lt).ne eq)
    · exact e
    · exact False.elim ((step j i gt).ne eq.symm)
  have hr : radiusSq i = radiusSq j := by
    unfold target at eq
    rw [ht] at eq
    have := (center_bounds j).1
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 6 * center j) (Nat.add_left_cancel eq)
  have hx : coord i = coord j := by
    rcases lt_trichotomy (coord i) (coord j) with lt | e | gt
    · exact False.elim ((jump i j lt).ne hr)
    · exact e
    · exact False.elim ((jump j i gt).ne hr.symm)
  unfold radiusSq at hr
  rw [hx] at hr
  have hy : i.2.2.val = j.2.2.val :=
    Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.add_left_cancel hr)
  unfold center at ht
  unfold coord at hx
  apply Prod.ext
  · apply Fin.ext
    split_ifs at ht <;> omega
  · apply Prod.ext
    · apply Fin.ext
      split_ifs at ht hx <;> omega
    · exact Fin.ext hy

-- Keep the index type abstract when passing from the injection to its
-- image, so elaboration never has to evaluate the large finite set.
private theorem counted {α : Type} [Fintype α] {k : ℕ} {P : ℕ → Prop}
    (f : α → ℕ) (hf : Function.Injective f) (hc : Fintype.card α = k)
    (hp : ∀ i, P (f i)) :
    ∃ s : Finset ℕ, s.card = k ∧ ∀ n ∈ s, P n := by
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, hc]
  · intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    exact hp i

theorem disk_coverage :
    ∃ s : Finset ℕ, s.card = 11250000 ∧
      ∀ n ∈ s, 7373170279850 < n ∧ n ≤ 8 * 7373170279850 ∧ 8 ∣ n ∧
        ∃ t R : ℕ, 0 < t ∧ R < t^2 ∧
          (∀ q ∈ R.primeFactors, q % 4 = 3 → Even (padicValNat q R)) ∧
          n = 4*t^3 + 6*t*R := by
  apply counted target target_injective
  · simp [Index, Fintype.card_prod]
  · intro i
    obtain ⟨lo, hi, hm⟩ := center_bounds i
    have hp := Nat.pow_le_pow_left lo 3
    have hq := Nat.pow_le_pow_left (show center i + 4 ≤ 24400 by omega) 3
    obtain ⟨left, right⟩ := target_bounds i
    refine ⟨by omega, by omega, ?_, center i, radiusSq i, by omega, ?_,
      Nat.eq_sq_add_sq_iff.mp ⟨coord i, i.2.2.val, rfl⟩, rfl⟩
    · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm
      refine ⟨32*k^3 + 3*k*radiusSq i, ?_⟩
      rw [target, hk]
      ring
    · exact (radius_bounds i).2.2.trans_le (by nlinarith only [lo])

end CubeDisk

theorem OMA.solution : OMA.R_oeis_a057905_R1_H2_R1_H2_R1.H1 :=
  CubeDisk.disk
