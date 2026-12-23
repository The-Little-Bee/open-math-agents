import OMAReductions.R_Erdos64_erdos_64_R1_H1_R7

-- Credit: @sashaMSU (first merged proof, #247550), @The-Little-Bee (shorter proof)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/247550

/-
The cyclic chain in @mrnavrc's reduction #158637 of @JamesSlash's cubic
case contains cycles of all lengths from three to seven times the number
of pieces. Each path from port 1 to port 2 can use three to seven vertices.
Give the first pieces as many extra vertices as possible, then join the
paths using the prescribed edges between pieces.

Formalized by @The-Little-Bee with Codex.
-/

open SimpleGraph

namespace SevenPieceChain

private def port (k j : ℕ) : Fin 7 :=
  let path : List (Fin 7) := match k with
    | 3 => [1, 0, 2]
    | 4 => [1, 4, 5, 2]
    | 5 => [1, 4, 6, 5, 2]
    | 6 => [1, 0, 3, 6, 5, 2]
    | _ => [1, 0, 3, 6, 4, 5, 2]
  path[j]?.getD 0

private def links : List (Fin 7 × Fin 7) :=
  [(1,0), (0,2), (1,4), (4,5), (5,2), (4,6), (6,5), (0,3), (3,6), (6,4)]

/-- The two ports, distinct vertices and edges of a path with k vertices. -/
private abbrev Good (k : ℕ) : Prop :=
  port k 0 = 1 ∧ port k (k-1) = 2 ∧
  (∀ i j : Fin k, port k i.val = port k j.val → i.val = j.val) ∧
  ∀ j : Fin k, j.val+1 < k → (port k j.val, port k (j.val+1)) ∈ links

private theorem paths (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 7) : Good k := by
  have table : ∀ t : Fin 8, 3 ≤ t.val → Good t.val := by decide
  exact table ⟨k, by omega⟩ lo

private theorem next_val {n : ℕ} [NeZero n] (i : Fin n) :
    (i.val + 1 < n ∧ (i+1 : Fin n).val = i.val + 1) ∨
    (i.val + 1 = n ∧ (i+1 : Fin n).val = 0) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [Fin.val_add_one]
    split
    · subst i
      simp
    · rename_i h
      have h' : i.val ≠ m := fun e => h (Fin.ext e)
      omega

private theorem cycle_of_next {V : Type} {G : SimpleGraph V} {n : ℕ}
    [NeZero n] (hn : 3 ≤ n) (f : Fin n → V) (hf : Function.Injective f)
    (he : ∀ x, G.Adj (f x) (f (x+1))) : cycleGraph n ⊑ G := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  intro x y h
  rcases cycleGraph_adj.mp h with h | h
  · rw [sub_eq_iff_eq_add'.mp h]
    exact (he y).symm
  · rw [sub_eq_iff_eq_add'.mp h]
    exact he x

/-- Find the interval of the partition that contains a given position. -/
private theorem locate (s : ℕ → ℕ) (hz : s 0 = 0) (x m : ℕ) (h : x < s (m+1)) :
    ∃ i : Fin (m+1), s i.val ≤ x ∧ x < s (i.val+1) := by
  induction m with
  | zero => exact ⟨0, by change s 0 ≤ x; omega, h⟩
  | succ m ih =>
    by_cases a : x < s (m+1)
    · obtain ⟨i,hi⟩ := ih a
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last _, Nat.le_of_not_lt a, h⟩

/-- Concatenate the chosen paths and close the last edge, including the
case of one piece, where the closing edge lies in that same piece. -/
private theorem assemble {V : Type} {G : SimpleGraph V} {m n : ℕ}
    (hn : 3 ≤ n) (v : Fin (m+1) → Fin 7 ↪ V)
    (inside : ∀ i a b, (a,b) ∈ links → G.Adj (v i a) (v i b))
    (disj : ∀ i j, i ≠ j → ∀ a b, v i a ≠ v j b)
    (join : ∀ i, G.Adj (v i 2) (v (i+1) 1))
    (s : ℕ → ℕ) (hz : s 0 = 0) (hend : s (m+1) = n)
    (gap : ∀ i, s i + 3 ≤ s (i+1) ∧ s (i+1) ≤ s i + 7) :
    cycleGraph n ⊑ G := by
  let : NeZero n := ⟨by omega⟩
  have mono : Monotone s := monotone_nat_of_le_succ fun i => by
    have := gap i
    omega
  let k (i : Fin (m+1)) := s (i.val+1) - s i.val
  have valid (i : Fin (m+1)) : 3 ≤ k i ∧ k i ≤ 7 := by
    have := gap i.val
    unfold k
    omega
  have covers (x : Fin n) : ∃ i : Fin (m+1),
      s i.val ≤ x.val ∧ x.val < s (i.val+1) :=
    locate s hz x.val m (hend.symm ▸ x.isLt)
  choose idx pos using covers
  let f (x : Fin n) := v (idx x) (port (k (idx x)) (x.val - s (idx x).val))
  have at_piece (x : Fin n) (i : Fin (m+1))
      (a : s i.val ≤ x.val) (b : x.val < s (i.val+1)) :
      f x = v i (port (k i) (x.val - s i.val)) := by
    have hx := pos x
    have e : idx x = i := by
      apply Fin.ext
      rcases lt_trichotomy (idx x).val i.val with h | h | h
      · have := mono (show (idx x).val+1 ≤ i.val from h)
        omega
      · exact h
      · have := mono (show i.val+1 ≤ (idx x).val from h)
        omega
    unfold f
    rw [e]
  apply cycle_of_next hn f
  · intro x y h
    have e : idx x = idx y := by
      by_contra ne
      exact disj _ _ ne _ _ h
    have hx := pos x
    have hy := pos y
    unfold f at h
    rw [e] at hx h
    have t := (paths _ (valid (idx y)).1 (valid (idx y)).2).2.2.1
      ⟨x.val - s (idx y).val, by unfold k; omega⟩
      ⟨y.val - s (idx y).val, by unfold k; omega⟩ ((v (idx y)).injective h)
    dsimp only at t
    exact Fin.ext (by omega)
  · intro x
    let i := idx x
    have hx : s i.val ≤ x.val ∧ x.val < s (i.val+1) := pos x
    obtain ⟨_,last,_,step⟩ := paths _ (valid i).1 (valid i).2
    have stop : s (i.val+1) ≤ n := hend ▸ mono (show i.val+1 ≤ m+1 from i.isLt)
    rw [at_piece x i hx.1 hx.2]
    by_cases inner : x.val+1 < s (i.val+1)
    · have hy : (x+1 : Fin n).val = x.val+1 := by
        have := next_val x
        omega
      rw [at_piece (x+1) i (by omega) (by omega),
          show (x+1 : Fin n).val - s i.val = (x.val - s i.val)+1 by omega]
      exact inside i _ _ (step ⟨x.val - s i.val, by unfold k; omega⟩
        (by dsimp only [k]; omega))
    · have end_x : x.val+1 = s (i.val+1) := by omega
      have start_y : (x+1 : Fin n).val = s (i+1 : Fin (m+1)).val := by
        rcases next_val i with ⟨a,b⟩ | ⟨a,b⟩
        · rw [b]
          have t := mono (show i.val+1+1 ≤ m+1 from a)
          have := gap (i.val+1)
          have hnext := next_val x
          omega
        · rw [b,hz]
          rw [a,hend] at end_x
          have := next_val x
          omega
      have hg := gap (i+1 : Fin (m+1)).val
      have first := (paths _ (valid (i+1)).1 (valid (i+1)).2).1
      rw [at_piece (x+1) (i+1) (by omega) (by omega),
          show x.val - s i.val = k i - 1 by unfold k; omega,
          last, start_y, Nat.sub_self, first]
      exact join i

end SevenPieceChain

open SevenPieceChain

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R7.H1 := by
  intro V G m h n lo hi
  obtain ⟨v,edges,disj,join⟩ := h
  have inside : ∀ i a b, (a,b) ∈ links → G.Adj (v i a) (v i b) := by
    intro i a b e
    obtain ⟨e01,e02,e03,e14,e25,e36,e45,e56,e64⟩ := edges i
    simp only [links, List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with h | h | h | h | h | h | h | h | h | h <;> cases h <;>
      first | assumption | apply Adj.symm; assumption
  -- The first i pieces use their 3i required vertices and at most 4i extra.
  let s (i : ℕ) := 3*i + min (n - 3*(m+1)) (4*i)
  exact assemble (by omega) v inside disj join s (by simp [s])
    (by unfold s; omega) (by intro i; unfold s; omega)
