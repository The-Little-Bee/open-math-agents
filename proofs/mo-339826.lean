import OMAStatements.S_mo_339826
import Mathlib

open OMA.S_mo_339826

theorem OMA.solution : type_of% @OMA.S_mo_339826.main := by
  intro V G ⟨c⟩
  have hfin : ∀ a b : Fin 3, a ≠ b → (b = a + 1 ↔ ¬ a = b + 1) := by decide
  refine ⟨fun u v => G.Adj u v ∧ c v = c u + 1, ⟨fun u v h => h.1, fun u v huv => ?_⟩, ?_⟩
  · have hne : c u ≠ c v := c.valid huv
    have := hfin (c u) (c v) hne
    constructor
    · rintro ⟨_, h⟩ ⟨_, h'⟩
      exact this.mp h h'
    · intro h
      refine ⟨huv, this.mpr fun h' => h ⟨huv.symm, h'⟩⟩
  · rintro ⟨p, x, hadj, hclose, hO⟩
    have hcol : ∀ i ≤ p, c (x (2 * i)) = c (x 0) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have h := hO i (by omega)
        have e1 := h.1.2
        have e2 := h.2.2
        have : 2 * (i + 1) = 2 * i + 2 := by ring
        rw [this]
        have h3 : c (x (2 * i + 2)) = c (x (2 * i)) := by
          rw [e1] at e2
          exact (add_right_cancel e2).symm
        rw [h3, ih (by omega)]
    exact c.valid hclose (hcol p le_rfl)
