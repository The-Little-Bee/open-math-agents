import OMAReductions.R_Green21_green_21_variants_fox_kleitman_modular_R2_H1_R1
import Mathlib.Tactic.LinearCombination

-- Credit: @MatEE404
/-!
Binary obstructions in the Fox--Kleitman modular variant of Green 21.

Credit: @The-Little-Bee. The reduction by @1-13rm0d (#260873) asks for
nine colours. See also @MatEE404 (#266687) for a related greedy argument.

The reusable statement is `Green21Binary.five`. Over any finite field,
each of the equations 2x + vy = 0 and (1 + v)x + y = 0 determines y
from x, and x from y. The four possible neighbours may coincide, so
inserting a vertex rules out at most four colours.

The greedy lemma ignores loops. On the units, putting y = x in either
equation gives (2 + v)x = 0, excluded by the final hypothesis of `five`.
The size and height bounds from the original problem play no role here.
-/

namespace Green21Binary

private theorem greedy {V : Type} [Fintype V] (R : V → V → Prop)
    (near : V → Finset V) (size : ∀ x, (near x).card ≤ 4)
    (cover : ∀ x y, R x y ∨ R y x → y ∈ near x) :
    ∃ c : V → Fin 5, ∀ x y, x ≠ y → c x = c y → ¬ R x y := by
  classical
  have fill (S : Finset V) : ∃ c : V → Fin 5,
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x = c y → ¬ R x y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a S ha ih =>
      obtain ⟨c, hc⟩ := ih
      have small : ((near a).image c).card < (Finset.univ : Finset (Fin 5)).card := by
        have h := Finset.card_image_le (f := c) (s := near a)
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt (h.trans (size a)) (by decide)
      obtain ⟨b, _, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card small
      refine ⟨fun z => if z = a then b else c z, ?_⟩
      intro x hx y hy ne same bad
      by_cases ex : x = a
      · subst x
        have eq : b = c y := by simpa [Ne.symm ne] using same
        exact fresh (Finset.mem_image.mpr ⟨y, cover a y (.inl bad), eq.symm⟩)
      by_cases ey : y = a
      · subst y
        have eq : c x = b := by simpa [ex] using same
        exact fresh (Finset.mem_image.mpr ⟨x, cover a x (.inr bad), eq⟩)
      exact hc x ((Finset.mem_insert.mp hx).resolve_left ex)
        y ((Finset.mem_insert.mp hy).resolve_left ey) ne (by simpa [ex, ey] using same) bad
  obtain ⟨c, hc⟩ := fill Finset.univ
  exact ⟨c, fun x y => hc x (Finset.mem_univ x) y (Finset.mem_univ y)⟩

/-- Five colours suffice over any finite field with these nonvanishing coefficients. -/
theorem five {K : Type} [Field K] [Fintype K] (v : K)
    (ht : (2 : K) ≠ 0) (hv : v ≠ 0) (ho : 1 + v ≠ 0) (hs : 2 + v ≠ 0) :
    ∃ col : Kˣ → Fin 5, ∀ a b : Kˣ, col a = col b →
      ((a : K) + a + v * b ≠ 0) ∧ ((a : K) + b + v * a ≠ 0) := by
  classical
  let R (x y : K) := x + x + v*y = 0 ∨ x + y + v*x = 0
  let near (x : K) : Finset K := {-(2*x)/v, -((1+v)*x), -(v*x)/2, -x/(1+v)}
  have cover (x y : K) (h : R x y ∨ R y x) : y ∈ near x := by
    simp only [near, Finset.mem_insert, Finset.mem_singleton]
    rcases h with (h|h)|(h|h)
    · exact .inl ((eq_div_iff hv).mpr (by linear_combination h))
    · exact .inr (.inl (by linear_combination h))
    · exact .inr (.inr (.inl ((eq_div_iff ht).mpr (by linear_combination h))))
    · exact .inr (.inr (.inr ((eq_div_iff ho).mpr (by linear_combination h))))
  obtain ⟨c, hc⟩ := greedy R near (fun _ => Finset.card_le_four) cover
  refine ⟨fun a => c a, ?_⟩
  intro a b same
  by_cases e : (a : K) = (b : K)
  · rw [← e]
    have h := mul_ne_zero hs a.ne_zero
    constructor <;> intro eq <;> apply h <;> linear_combination eq
  exact ⟨fun h => hc a b e same (.inl h), fun h => hc a b e same (.inr h)⟩

end Green21Binary

theorem OMA.solution :
    OMA.R_Green21_green_21_variants_fox_kleitman_modular_R2_H1_R1.H1 := by
  intro p hp _ u h₀ h₁ _ subs _
  let _ : Fact p.Prime := ⟨hp⟩
  have ht := subs {0,1} (by simp)
  have ho := subs {0,2} (by simp)
  have hs := subs Finset.univ Finset.univ_nonempty
  rw [Fin.sum_univ_three] at hs
  simp [h₀, h₁, one_add_one_eq_two] at ht ho hs
  obtain ⟨c, hc⟩ := Green21Binary.five (u 2 : ZMod p) ht (u 2).ne_zero ho hs
  refine ⟨fun x => (c x).castLE (by decide : 5 ≤ 9), ?_⟩
  intro a b same
  have hval := congrArg (fun z : Fin 9 => z.val) same
  exact hc a b (Fin.ext hval)
