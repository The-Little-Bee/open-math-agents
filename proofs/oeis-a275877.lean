import OMAStatements.S_oeis_a275877

-- Credit: @LiJiaHua1024

namespace OMA.Proof_oeis_a275877

open OMA.S_oeis_a275877

/-! ### Section 1: Greedy Table Properties -/

def iabs (z : ℤ) : ℤ := if 0 ≤ z then z else -z

lemma iabs_nonneg (z : ℤ) : 0 ≤ iabs z := by
  unfold iabs; split_ifs <;> omega

lemma iabs_neg (z : ℤ) : iabs (-z) = iabs z := by
  unfold iabs; split_ifs <;> omega

lemma iabs_of_nonneg {z : ℤ} (h : 0 ≤ z) : iabs z = z := by
  unfold iabs; rw [if_pos h]

lemma iabs_of_neg {z : ℤ} (h : z < 0) : iabs z = -z := by
  unfold iabs; rw [if_neg (by omega)]

lemma getD_concat_length : ∀ (l : List ℕ) (x : ℕ), (l ++ [x]).getD l.length 0 = x
  | [], _ => rfl
  | _ :: tl, x => getD_concat_length tl x

lemma getD_concat_of_lt : ∀ {l : List ℕ} {x j : ℕ}, j < l.length → (l ++ [x]).getD j 0 = l.getD j 0
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | _ :: tl, _, j + 1, h => getD_concat_of_lt (l := tl) (by simp at h; omega)

lemma getD_le_sum : ∀ (l : List ℕ) (j : ℕ), l.getD j 0 ≤ l.sum
  | [], _ => by simp [List.getD]
  | _ :: _, 0 => by simp [List.getD]
  | h :: tl, j + 1 => by
    have ih := getD_le_sum tl j
    simp only [List.getD, List.getElem?_cons_succ, Option.getD, List.sum_cons] at ih ⊢
    omega

lemma tab_length (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

def admSet (n : ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ∀ j < n, SameLine (pos j) (pos n) → (tab n).getD j 0 ≠ m}

lemma v_eq_sInf (n : ℕ) : v n = sInf (admSet n) := by
  unfold v
  rw [tab]
  have h := getD_concat_length (tab n) (next (tab n))
  rw [tab_length n] at h
  rw [h]
  unfold next admSet
  simp only [tab_length n]

lemma tab_getD_eq_v {j n : ℕ} (h : j < n) : (tab n).getD j 0 = v j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.«lt_succ_iff_lt_or_eq».«mp» h with hlt | rfl
    · rw [tab, getD_concat_of_lt (by rw [tab_length]; exact hlt), ih hlt]
    · rfl

lemma admSet_nonempty (n : ℕ) : (admSet n).Nonempty := by
  refine ⟨1 + (tab n).sum, by omega, ?_⟩
  intro j _ _
  have := getD_le_sum (tab n) j
  omega

lemma v_mem_admSet (n : ℕ) : v n ∈ admSet n := by
  rw [v_eq_sInf]
  exact Nat.sInf_mem (admSet_nonempty n)

lemma v_pos (n : ℕ) : 0 < v n := (v_mem_admSet n).1

lemma v_ne_of_lt {j n : ℕ} (hjn : j < n) (hl : SameLine (pos j) (pos n)) : v j ≠ v n := by
  have h := (v_mem_admSet n).2 j hjn hl
  rwa [tab_getD_eq_v hjn] at h

lemma sameLine_symm {c d : ℤ × ℤ} (h : SameLine c d) : SameLine d c := by
  unfold SameLine at h ⊢
  rcases h with h1 | h2 | h3 | h4
  · exact Or.inl h1.symm
  · exact Or.inr (Or.inl h2.symm)
  · exact Or.inr (Or.inr (Or.inl h3.symm))
  · exact Or.inr (Or.inr (Or.inr h4.symm))

lemma v_ne_of_sameLine {i j : ℕ} (hij : i ≠ j) (hl : SameLine (pos i) (pos j)) : v i ≠ v j := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact v_ne_of_lt hlt hl
  · exact (v_ne_of_lt hgt (sameLine_symm hl)).symm

lemma exists_blocker {n m : ℕ} (hm : 0 < m) (hlt : m < v n) :
    ∃ j < n, SameLine (pos j) (pos n) ∧ v j = m := by
  by_contra hno
  have hadm : m ∈ admSet n := by
    refine ⟨hm, fun j hjn hl heq => ?_⟩
    rw [tab_getD_eq_v hjn] at heq
    exact hno ⟨j, hjn, hl, heq⟩
  have hle : v n ≤ m := by
    rw [v_eq_sInf]
    exact Nat.sInf_le hadm
  omega

/-! ### Section 2: Square Spiral Geometry -/

lemma dir_four_mul (s : ℕ) : dir (4 * s) = (1, 0) := by
  have h0 : (4 * s) % 4 = 0 := by omega
  simp [dir, h0]

lemma dir_four_add_one (s : ℕ) : dir (4 * s + 1) = (0, 1) := by
  have h0 : (4 * s + 1) % 4 = 1 := by omega
  simp [dir, h0]

lemma dir_four_add_two (s : ℕ) : dir (4 * s + 2) = (-1, 0) := by
  have h0 : (4 * s + 2) % 4 = 2 := by omega
  simp [dir, h0]

lemma dir_four_add_three (s : ℕ) : dir (4 * s + 3) = (0, -1) := by
  have h0 : (4 * s + 3) % 4 = 3 := by omega
  simp [dir, h0]

lemma moves_succ (R : ℕ) : moves (R + 1) = moves R ++ List.replicate (R / 2 + 1) (dir R) := by
  simp [moves, List.range_succ]

lemma moves_length_ge (R : ℕ) : R ≤ (moves R).length := by
  induction R with
  | zero => simp [moves]
  | succ R ih =>
    rw [moves_succ, List.length_append, List.length_replicate]
    omega

lemma moves_take_eq_of_le {k R₁ R₂ : ℕ} (hk : k ≤ (moves R₁).length) (hR : R₁ ≤ R₂) :
    (moves R₂).take k = (moves R₁).take k := by
  induction hR with
  | refl => rfl
  | @step m hm ih =>
    rw [moves_succ, List.take_append_of_le_length (le_trans hk (by
      clear ih
      induction hm with
      | refl => exact le_rfl
      | step _ ih2 => rw [moves_succ, List.length_append]; omega)), ih]

lemma pos_eq_take_moves {k R : ℕ} (hk : k ≤ (moves R).length) :
    pos k = ((moves R).take k).sum := by
  unfold pos
  have hk2 : k ≤ (moves (2 * k + 2)).length := by
    have := moves_length_ge (2 * k + 2)
    omega
  rcases le_total R (2 * k + 2) with hle | hge
  · rw [moves_take_eq_of_le hk hle]
  · rw [← moves_take_eq_of_le hk2 hge]

lemma sum_replicate_pair : ∀ (n : ℕ) (p : ℤ × ℤ),
    (List.replicate n p).sum = ((n : ℤ) * p.1, (n : ℤ) * p.2)
  | 0, _ => by ext <;> simp
  | n + 1, (x, y) => by
    rw [List.replicate_succ, List.sum_cons, sum_replicate_pair n (x, y)]
    exact Prod.ext (by simp; ring) (by simp; ring)

lemma pos_moves_add {R t : ℕ} (ht : t ≤ R / 2 + 1) :
    pos ((moves R).length + t) =
      ((moves R).sum.1 + (t : ℤ) * (dir R).1, (moves R).sum.2 + (t : ℤ) * (dir R).2) := by
  have hk : (moves R).length + t ≤ (moves (R + 1)).length := by
    rw [moves_succ, List.length_append, List.length_replicate]
    omega
  rw [pos_eq_take_moves hk, moves_succ, List.take_append, Nat.add_sub_cancel_left,
      List.take_of_length_le (by omega), List.take_replicate, Nat.min_eq_left ht,
      List.sum_append, sum_replicate_pair]
  ext <;> rfl

lemma moves_four_mul (s : ℕ) :
    (moves (4 * s)).length = 4 * s * s + 2 * s ∧
    (moves (4 * s)).sum = (-(s : ℤ), -(s : ℤ)) := by
  induction s with
  | zero =>
    refine ⟨by simp [moves], ?_⟩
    simp [moves]; ext <;> rfl
  | succ s ih =>
    rcases ih with ⟨hlen, hsum⟩
    have h4 : 4 * (s + 1) = 4 * s + 1 + 1 + 1 + 1 := by omega
    rw [h4]
    have l0 : (4 * s) / 2 + 1 = 2 * s + 1 := by omega
    have l1 : (4 * s + 1) / 2 + 1 = 2 * s + 1 := by omega
    have l2 : (4 * s + 2) / 2 + 1 = 2 * s + 2 := by omega
    have l3 : (4 * s + 3) / 2 + 1 = 2 * s + 2 := by omega
    simp only [moves_succ, List.length_append, List.length_replicate, List.sum_append,
      sum_replicate_pair, hlen, hsum, dir_four_mul, dir_four_add_one, dir_four_add_two,
      dir_four_add_three, l0, l1, l2, l3]
    exact ⟨by ring, Prod.ext (by simp; ring) (by simp; ring)⟩

lemma moves_four_add_one (s : ℕ) :
    (moves (4 * s + 1)).length = 4 * s * s + 4 * s + 1 ∧
    (moves (4 * s + 1)).sum = ((s : ℤ) + 1, -(s : ℤ)) := by
  rcases moves_four_mul s with ⟨hlen, hsum⟩
  have l0 : (4 * s) / 2 + 1 = 2 * s + 1 := by omega
  rw [moves_succ, List.length_append, List.length_replicate, List.sum_append,
      sum_replicate_pair, hlen, hsum, dir_four_mul, l0]
  exact ⟨by ring, Prod.ext (by simp; ring) (by simp)⟩

lemma moves_four_add_two (s : ℕ) :
    (moves (4 * s + 2)).length = 4 * s * s + 6 * s + 2 ∧
    (moves (4 * s + 2)).sum = ((s : ℤ) + 1, (s : ℤ) + 1) := by
  rcases moves_four_add_one s with ⟨hlen, hsum⟩
  have l1 : (4 * s + 1) / 2 + 1 = 2 * s + 1 := by omega
  have hrew : 4 * s + 2 = (4 * s + 1) + 1 := by omega
  rw [hrew, moves_succ, List.length_append, List.length_replicate, List.sum_append,
      sum_replicate_pair, hlen, hsum, dir_four_add_one, l1]
  exact ⟨by ring, Prod.ext (by simp) (by simp; ring)⟩

lemma moves_four_add_three (s : ℕ) :
    (moves (4 * s + 3)).length = 4 * s * s + 8 * s + 4 ∧
    (moves (4 * s + 3)).sum = (-((s : ℤ) + 1), (s : ℤ) + 1) := by
  rcases moves_four_add_two s with ⟨hlen, hsum⟩
  have l2 : (4 * s + 2) / 2 + 1 = 2 * s + 2 := by omega
  have hrew : 4 * s + 3 = (4 * s + 2) + 1 := by omega
  rw [hrew, moves_succ, List.length_append, List.length_replicate, List.sum_append,
      sum_replicate_pair, hlen, hsum, dir_four_add_two, l2]
  exact ⟨by ring, Prod.ext (by simp; ring) (by simp)⟩

def idxEast (s : ℕ) : ℕ := 4 * s * s - 3 * s
def idxWest (s : ℕ) : ℕ := 4 * s * s + s

lemma pos_idxEast {s : ℕ} (hs : 1 ≤ s) : pos (idxEast s) = ((s : ℤ), 0) := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  rcases moves_four_add_one u with ⟨hlen, hsum⟩
  have ht : u ≤ (4 * u + 1) / 2 + 1 := by omega
  have hsq : 4 * (u + 1) * (u + 1) = 4 * u * u + 8 * u + 4 := by ring
  have heq : idxEast (u + 1) = (moves (4 * u + 1)).length + u := by
    unfold idxEast; rw [hlen, hsq]; omega
  rw [heq, pos_moves_add ht, hsum, dir_four_add_one]
  ext <;> simp

lemma pos_idxWest {s : ℕ} (hs : 1 ≤ s) : pos (idxWest s) = (-(s : ℤ), 0) := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  rcases moves_four_add_three u with ⟨hlen, hsum⟩
  have ht : u + 1 ≤ (4 * u + 3) / 2 + 1 := by omega
  have hsq : 4 * (u + 1) * (u + 1) = 4 * u * u + 8 * u + 4 := by ring
  have heq : idxWest (u + 1) = (moves (4 * u + 3)).length + (u + 1) := by
    unfold idxWest; rw [hlen, hsq]
  rw [heq, pos_moves_add ht, hsum, dir_four_add_three]
  ext <;> simp

lemma pos_shell_bound (s : ℕ) :
    ∀ j ≤ 4 * s * s + 2 * s, iabs (pos j).1 ≤ (s : ℤ) ∧ iabs (pos j).2 ≤ (s : ℤ) := by
  induction s with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [pos, moves, iabs]
  | succ u ih =>
    intro j hj
    have h4_ub : j ≤ 4 * u * u + 10 * u + 6 := by
      calc j ≤ 4 * (u + 1) * (u + 1) + 2 * (u + 1) := hj
      _ = 4 * u * u + 10 * u + 6 := by ring
    by_cases h0 : j ≤ 4 * u * u + 2 * u
    · rcases ih j h0 with ⟨hx, hy⟩
      exact ⟨by omega, by omega⟩
    · by_cases h1 : j ≤ 4 * u * u + 4 * u + 1
      · rcases moves_four_mul u with ⟨hlen, hsum⟩
        have ht : j - (4 * u * u + 2 * u) ≤ (4 * u) / 2 + 1 := by omega
        have hj_eq : j = (moves (4 * u)).length + (j - (4 * u * u + 2 * u)) := by rw [hlen]; omega
        rw [hj_eq, pos_moves_add ht, hsum, dir_four_mul]
        simp only [mul_one, mul_zero, add_zero]
        unfold iabs; refine ⟨?_, ?_⟩ <;> split_ifs <;> omega
      · by_cases h2 : j ≤ 4 * u * u + 6 * u + 2
        · rcases moves_four_add_one u with ⟨hlen, hsum⟩
          have ht : j - (4 * u * u + 4 * u + 1) ≤ (4 * u + 1) / 2 + 1 := by omega
          have hj_eq : j = (moves (4 * u + 1)).length + (j - (4 * u * u + 4 * u + 1)) := by
            rw [hlen]; omega
          rw [hj_eq, pos_moves_add ht, hsum, dir_four_add_one]
          simp only [mul_zero, mul_one, add_zero]
          unfold iabs; refine ⟨?_, ?_⟩ <;> split_ifs <;> omega
        · by_cases h3 : j ≤ 4 * u * u + 8 * u + 4
          · rcases moves_four_add_two u with ⟨hlen, hsum⟩
            have ht : j - (4 * u * u + 6 * u + 2) ≤ (4 * u + 2) / 2 + 1 := by omega
            have hj_eq : j = (moves (4 * u + 2)).length + (j - (4 * u * u + 6 * u + 2)) := by
              rw [hlen]; omega
            rw [hj_eq, pos_moves_add ht, hsum, dir_four_add_two]
            simp only [mul_neg, mul_one, mul_zero, add_zero]
            unfold iabs; refine ⟨?_, ?_⟩ <;> split_ifs <;> omega
          · rcases moves_four_add_three u with ⟨hlen, hsum⟩
            have ht : j - (4 * u * u + 8 * u + 4) ≤ (4 * u + 3) / 2 + 1 := by omega
            have hj_eq : j = (moves (4 * u + 3)).length + (j - (4 * u * u + 8 * u + 4)) := by
              rw [hlen]; omega
            rw [hj_eq, pos_moves_add ht, hsum, dir_four_add_three]
            simp only [mul_zero, mul_neg, mul_one, add_zero]
            unfold iabs; refine ⟨?_, ?_⟩ <;> split_ifs <;> omega

lemma pos_lt_idxEast {s j : ℕ} (hs : 1 ≤ s) (hj : j < idxEast s) :
    iabs (pos j).1 ≤ (s : ℤ) ∧ iabs (pos j).2 ≤ (s : ℤ) ∧
    ((pos j).1 = (s : ℤ) → -(s : ℤ) ≤ (pos j).2 ∧ (pos j).2 < 0) := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  have hsq : 4 * (u + 1) * (u + 1) = 4 * u * u + 8 * u + 4 := by ring
  have hj_ub : j < 4 * u * u + 5 * u + 1 := by unfold idxEast at hj; rw [hsq] at hj; omega
  by_cases h0 : j ≤ 4 * u * u + 2 * u
  · rcases pos_shell_bound u j h0 with ⟨hx, hy⟩
    refine ⟨by omega, by omega, ?_⟩
    unfold iabs at hx; split_ifs at hx <;> omega
  · by_cases h1 : j ≤ 4 * u * u + 4 * u + 1
    · rcases moves_four_mul u with ⟨hlen, hsum⟩
      have ht : j - (4 * u * u + 2 * u) ≤ (4 * u) / 2 + 1 := by omega
      have hj_eq : j = (moves (4 * u)).length + (j - (4 * u * u + 2 * u)) := by rw [hlen]; omega
      rw [hj_eq, pos_moves_add ht, hsum, dir_four_mul]
      simp only [mul_one, mul_zero, add_zero]
      exact ⟨by unfold iabs; split_ifs <;> omega, by unfold iabs; split_ifs <;> omega, by omega⟩
    · rcases moves_four_add_one u with ⟨hlen, hsum⟩
      have ht : j - (4 * u * u + 4 * u + 1) ≤ (4 * u + 1) / 2 + 1 := by omega
      have hj_eq : j = (moves (4 * u + 1)).length + (j - (4 * u * u + 4 * u + 1)) := by
        rw [hlen]; omega
      rw [hj_eq, pos_moves_add ht, hsum, dir_four_add_one]
      simp only [mul_zero, mul_one, add_zero]
      exact ⟨by unfold iabs; split_ifs <;> omega, by unfold iabs; split_ifs <;> omega, by omega⟩

lemma pos_lt_idxWest {s j : ℕ} (hs : 1 ≤ s) (hj : j < idxWest s) :
    iabs (pos j).1 ≤ (s : ℤ) ∧ iabs (pos j).2 ≤ (s : ℤ) ∧
    ((pos j).1 = -(s : ℤ) → 0 < (pos j).2 ∧ (pos j).2 ≤ (s : ℤ)) := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  have hsq : 4 * (u + 1) * (u + 1) = 4 * u * u + 8 * u + 4 := by ring
  have hj_ub : j < 4 * u * u + 9 * u + 5 := by unfold idxWest at hj; rw [hsq] at hj; omega
  by_cases h0 : j ≤ 4 * u * u + 2 * u
  · rcases pos_shell_bound u j h0 with ⟨hx, hy⟩
    refine ⟨by omega, by omega, ?_⟩
    unfold iabs at hx; split_ifs at hx <;> omega
  · by_cases h1 : j ≤ 4 * u * u + 4 * u + 1
    · rcases moves_four_mul u with ⟨hlen, hsum⟩
      have ht : j - (4 * u * u + 2 * u) ≤ (4 * u) / 2 + 1 := by omega
      have hj_eq : j = (moves (4 * u)).length + (j - (4 * u * u + 2 * u)) := by rw [hlen]; omega
      rw [hj_eq, pos_moves_add ht, hsum, dir_four_mul]
      simp only [mul_one, mul_zero, add_zero]
      exact ⟨by unfold iabs; split_ifs <;> omega, by unfold iabs; split_ifs <;> omega, by omega⟩
    · by_cases h2 : j ≤ 4 * u * u + 6 * u + 2
      · rcases moves_four_add_one u with ⟨hlen, hsum⟩
        have ht : j - (4 * u * u + 4 * u + 1) ≤ (4 * u + 1) / 2 + 1 := by omega
        have hj_eq : j = (moves (4 * u + 1)).length + (j - (4 * u * u + 4 * u + 1)) := by
          rw [hlen]; omega
        rw [hj_eq, pos_moves_add ht, hsum, dir_four_add_one]
        simp only [mul_zero, mul_one, add_zero]
        exact ⟨by unfold iabs; split_ifs <;> omega, by unfold iabs; split_ifs <;> omega, by omega⟩
      · by_cases h3 : j ≤ 4 * u * u + 8 * u + 4
        · rcases moves_four_add_two u with ⟨hlen, hsum⟩
          have ht : j - (4 * u * u + 6 * u + 2) ≤ (4 * u + 2) / 2 + 1 := by omega
          have hj_eq : j = (moves (4 * u + 2)).length + (j - (4 * u * u + 6 * u + 2)) := by
            rw [hlen]; omega
          rw [hj_eq, pos_moves_add ht, hsum, dir_four_add_two]
          simp only [mul_neg, mul_one, mul_zero, add_zero]
          exact ⟨by unfold iabs; split_ifs <;> omega, by unfold iabs; split_ifs <;> omega, by omega⟩
        · rcases moves_four_add_three u with ⟨hlen, hsum⟩
          have ht : j - (4 * u * u + 8 * u + 4) ≤ (4 * u + 3) / 2 + 1 := by omega
          have hj_eq : j = (moves (4 * u + 3)).length + (j - (4 * u * u + 8 * u + 4)) := by
            rw [hlen]; omega
          rw [hj_eq, pos_moves_add ht, hsum, dir_four_add_three]
          simp only [mul_zero, mul_neg, mul_one, add_zero]
          exact ⟨by unfold iabs; split_ifs <;> omega, by unfold iabs; split_ifs <;> omega, by omega⟩

/-! ### Section 3: Piecewise-Linear Dual Certificate & Pointwise Dominance -/

def semiBlocks (x y Y : ℤ) : Prop :=
  (y = Y ∧ ((0 < Y ∧ 0 < x ∧ x ≤ Y) ∨ (Y < 0 ∧ Y ≤ x ∧ x < 0))) ∨
  ((Y = y - x ∨ Y = y + x) ∧ iabs x ≤ iabs Y ∧ iabs y ≤ iabs Y)

instance (x y Y : ℤ) : Decidable (semiBlocks x y Y) := by
  unfold semiBlocks; infer_instance

def uWt (K : ℕ) (Y : ℤ) : ℤ :=
  if Y = 0 ∨ 5 * (K : ℤ) < iabs Y then 0
  else if iabs Y ≤ 2 * (K : ℤ) then 25 * (K : ℤ) - 7 * iabs Y
  else if iabs Y ≤ 3 * (K : ℤ) then 21 * (K : ℤ) - 5 * iabs Y
  else 15 * (K : ℤ) - 3 * iabs Y

def rWt (K : ℕ) (y : ℤ) : ℤ :=
  if y = 0 then 19 * (K : ℤ)
  else if iabs y ≤ (K : ℤ) then 8 * (K : ℤ) - 5 * iabs y
  else if iabs y ≤ 2 * (K : ℤ) then 6 * (K : ℤ) - 3 * iabs y
  else 0

def cWt (K : ℕ) (x : ℤ) : ℤ :=
  if iabs x ≤ (K : ℤ) then 30 * (K : ℤ) - 16 * iabs x
  else if iabs x ≤ 2 * (K : ℤ) then 25 * (K : ℤ) - 11 * iabs x
  else if iabs x ≤ 3 * (K : ℤ) then 9 * (K : ℤ) - 3 * iabs x
  else 0

def dWt (K : ℕ) (d : ℤ) : ℤ :=
  if iabs d ≤ (K : ℤ) then 12 * (K : ℤ) - 9 * iabs d
  else if iabs d ≤ 2 * (K : ℤ) then 6 * (K : ℤ) - 3 * iabs d
  else 0

lemma uWt_nonneg (K : ℕ) (Y : ℤ) : 0 ≤ uWt K Y := by
  have := iabs_nonneg Y; unfold uWt; omega

lemma uWt_le_cap (K : ℕ) (Y : ℤ) : uWt K Y ≤ 25 * (K : ℤ) := by
  have := iabs_nonneg Y; unfold uWt; omega

lemma rWt_nonneg (K : ℕ) (y : ℤ) : 0 ≤ rWt K y := by
  have := iabs_nonneg y; unfold rWt; omega

lemma cWt_nonneg (K : ℕ) (x : ℤ) : 0 ≤ cWt K x := by
  have := iabs_nonneg x; unfold cWt; omega

lemma dWt_nonneg (K : ℕ) (d : ℤ) : 0 ≤ dWt K d := by
  have := iabs_nonneg d; unfold dWt; omega

lemma uWt_neg (K : ℕ) (Y : ℤ) : uWt K (-Y) = uWt K Y := by
  unfold uWt iabs; omega

lemma rWt_neg (K : ℕ) (y : ℤ) : rWt K (-y) = rWt K y := by
  unfold rWt iabs; omega

lemma cWt_neg (K : ℕ) (x : ℤ) : cWt K (-x) = cWt K x := by
  unfold cWt iabs; omega

lemma dWt_neg (K : ℕ) (d : ℤ) : dWt K (-d) = dWt K d := by
  unfold dWt iabs; omega

lemma semiBlocks_neg {x y Y : ℤ} (h : semiBlocks x y Y) : semiBlocks (-x) (-y) (-Y) := by
  unfold semiBlocks at h ⊢
  rcases h with ⟨rfl, h1 | h2⟩ | ⟨hY | hY, hx, hy⟩
  · left; refine ⟨rfl, Or.inr ?_⟩; omega
  · left; refine ⟨rfl, Or.inl ?_⟩; omega
  · right
    refine ⟨Or.inl (by omega), ?_, ?_⟩
    · rw [iabs_neg, iabs_neg]; exact hx
    · rw [iabs_neg, iabs_neg]; exact hy
  · right
    refine ⟨Or.inr (by omega), ?_, ?_⟩
    · rw [iabs_neg, iabs_neg]; exact hx
    · rw [iabs_neg, iabs_neg]; exact hy

lemma pointwise_pos_x (K : ℕ) {x y : ℤ} (hx : 0 < x) :
    (if semiBlocks x y y then uWt K y else 0) +
    (if semiBlocks x y (y - x) then uWt K (y - x) else 0) +
    (if semiBlocks x y (y + x) then uWt K (y + x) else 0) ≤
      rWt K y + cWt K x + dWt K (x - y) := by
  have hx_abs : iabs x = x := iabs_of_nonneg (by omega)
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · -- Case y < 0
    have hy_abs : iabs y = -y := iabs_of_neg hy_neg
    have hxy_abs : iabs (x - y) = x - y := iabs_of_nonneg (by omega)
    have hyx_abs : iabs (y - x) = x - y := by
      have : y - x = -(x - y) := by ring
      rw [this, iabs_neg, hxy_abs]
    have nb1 : ¬ semiBlocks x y y := by
      unfold semiBlocks iabs; intro h
      rcases h with ⟨_, h1 | h2⟩ | ⟨h1 | h2, _, _⟩ <;> omega
    have nb3 : ¬ semiBlocks x y (y + x) := by
      unfold semiBlocks iabs; intro h
      rcases h with ⟨h0, _⟩ | ⟨h1 | _, hax, hay⟩ <;> omega
    rw [if_neg nb1, if_neg nb3]
    have hu2 : (if semiBlocks x y (y - x) then uWt K (y - x) else 0) ≤ uWt K (y - x) := by
      have := uWt_nonneg K (y - x); omega
    have hmain : uWt K (y - x) ≤ rWt K y + cWt K x + dWt K (x - y) := by
      unfold uWt rWt cWt dWt
      rw [hyx_abs, hy_abs, hx_abs, hxy_abs]
      omega
    omega
  · -- Case y = 0
    have hu1 : (if semiBlocks x 0 0 then uWt K 0 else 0) = 0 := by
      have : uWt K 0 = 0 := by unfold uWt; rw [if_pos (Or.inl rfl)]
      rw [this]; split_ifs <;> rfl
    have hu2 : (if semiBlocks x 0 (0 - x) then uWt K (0 - x) else 0) ≤ uWt K x := by
      have hsub : (0 : ℤ) - x = -x := by ring
      rw [hsub, uWt_neg]
      have := uWt_nonneg K x; omega
    have hu3 : (if semiBlocks x 0 (0 + x) then uWt K (0 + x) else 0) ≤ uWt K x := by
      rw [zero_add]
      have := uWt_nonneg K x; omega
    have hmain : 2 * uWt K x ≤ rWt K 0 + cWt K x + dWt K (x - 0) := by
      rw [sub_zero]
      unfold uWt rWt cWt dWt
      rw [hx_abs]
      omega
    omega
  · -- Case y > 0
    have hy_abs : iabs y = y := iabs_of_nonneg (by omega)
    have hypx_abs : iabs (y + x) = y + x := iabs_of_nonneg (by omega)
    have nb2 : ¬ semiBlocks x y (y - x) := by
      unfold semiBlocks iabs; intro h
      rcases h with ⟨h0, _⟩ | ⟨_ | h2, hax, hay⟩ <;> omega
    rw [if_neg nb2]
    rcases le_or_gt x y with hxley | hy_lt_x
    · -- Subcase 0 < x ≤ y
      have hd_abs : iabs (x - y) = y - x := by
        have : x - y = -(y - x) := by ring
        rw [this, iabs_neg, iabs_of_nonneg (by omega)]
      have hu1 : (if semiBlocks x y y then uWt K y else 0) ≤ uWt K y := by
        have := uWt_nonneg K y; omega
      have hu3 : (if semiBlocks x y (y + x) then uWt K (y + x) else 0) ≤ uWt K (y + x) := by
        have := uWt_nonneg K (y + x); omega
      have hmain : uWt K y + uWt K (y + x) ≤ rWt K y + cWt K x + dWt K (x - y) := by
        unfold uWt rWt cWt dWt
        rw [hy_abs, hypx_abs, hx_abs, hd_abs]
        omega
      omega
    · -- Subcase 0 < y < x
      have hd_abs : iabs (x - y) = x - y := iabs_of_nonneg (by omega)
      have nb1 : ¬ semiBlocks x y y := by
        unfold semiBlocks iabs; intro h
        rcases h with ⟨_, h1 | h2⟩ | ⟨h1 | h2, _, _⟩ <;> omega
      rw [if_neg nb1]
      have hu3 : (if semiBlocks x y (y + x) then uWt K (y + x) else 0) ≤ uWt K (y + x) := by
        have := uWt_nonneg K (y + x); omega
      have hmain : uWt K (y + x) ≤ rWt K y + cWt K x + dWt K (x - y) := by
        unfold uWt rWt cWt dWt
        rw [hypx_abs, hy_abs, hx_abs, hd_abs]
        omega
      omega

lemma pointwise_dominance (K : ℕ) {x y : ℤ} (hx : x ≠ 0) :
    (if semiBlocks x y y then uWt K y else 0) +
    (if semiBlocks x y (y - x) then uWt K (y - x) else 0) +
    (if semiBlocks x y (y + x) then uWt K (y + x) else 0) ≤
      rWt K y + cWt K x + dWt K (x - y) := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have h := pointwise_pos_x K (x := -x) (y := -y) (by omega)
    rw [rWt_neg, cWt_neg] at h
    have hd : -x - -y = -(x - y) := by ring
    rw [hd, dWt_neg] at h
    have h1 : (if semiBlocks x y y then uWt K y else 0) ≤
        (if semiBlocks (-x) (-y) (-y) then uWt K (-y) else 0) := by
      split_ifs with ha hb
      · rw [uWt_neg]
      · exact absurd (semiBlocks_neg ha) hb
      · exact uWt_nonneg K (-y)
      · rfl
    have h2 : (if semiBlocks x y (y - x) then uWt K (y - x) else 0) ≤
        (if semiBlocks (-x) (-y) (-y - -x) then uWt K (-y - -x) else 0) := by
      have heq : -y - -x = -(y - x) := by ring
      rw [heq]
      split_ifs with ha hb
      · rw [uWt_neg]
      · exact absurd (semiBlocks_neg ha) hb
      · exact uWt_nonneg K (-(y - x))
      · rfl
    have h3 : (if semiBlocks x y (y + x) then uWt K (y + x) else 0) ≤
        (if semiBlocks (-x) (-y) (-y + -x) then uWt K (-y + -x) else 0) := by
      have heq : -y + -x = -(y + x) := by ring
      rw [heq]
      split_ifs with ha hb
      · rw [uWt_neg]
      · exact absurd (semiBlocks_neg ha) hb
      · exact uWt_nonneg K (-(y + x))
      · rfl
    omega
  · exact pointwise_pos_x K hpos

/-! ### Section 4: Exact Finite Sum Evaluation -/

lemma sum_Icc_shift (a K : ℕ) (f : ℕ → ℤ) :
    ∑ s ∈ Finset.Icc (a + 1) (a + K), f s = ∑ i ∈ Finset.range K, f (a + 1 + i) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc (a + 1) (a + (k + 1)) =
        insert (a + 1 + k) (Finset.Icc (a + 1) (a + k)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih, Finset.sum_range_succ]
    ring

lemma sum_Icc_five_blocks (K : ℕ) (f : ℕ → ℤ) :
    ∑ s ∈ Finset.Icc 1 (5 * K), f s =
      (∑ i ∈ Finset.range K, f (1 + i)) +
      (∑ i ∈ Finset.range K, f (K + 1 + i)) +
      (∑ i ∈ Finset.range K, f (2 * K + 1 + i)) +
      (∑ i ∈ Finset.range K, f (3 * K + 1 + i)) +
      (∑ i ∈ Finset.range K, f (4 * K + 1 + i)) := by
  have split_at : ∀ a b c : ℕ, a ≤ b → b ≤ c →
      ∑ s ∈ Finset.Icc (a + 1) c, f s =
        (∑ s ∈ Finset.Icc (a + 1) b, f s) + (∑ s ∈ Finset.Icc (b + 1) c, f s) := by
    intro a b c hab hbc
    have hunion : Finset.Icc (a + 1) c = Finset.Icc (a + 1) b ∪ Finset.Icc (b + 1) c := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [split_at 0 (4 * K) (5 * K) (by omega) (by omega),
      split_at 0 (3 * K) (4 * K) (by omega) (by omega),
      split_at 0 (2 * K) (3 * K) (by omega) (by omega),
      split_at 0 K (2 * K) (by omega) (by omega)]
  have h1 := sum_Icc_shift 0 K f
  have h2 := sum_Icc_shift K K f
  have h3 := sum_Icc_shift (2 * K) K f
  have h4 := sum_Icc_shift (3 * K) K f
  have h5 := sum_Icc_shift (4 * K) K f
  simp only [zero_add] at h1
  have e2 : K + K = 2 * K := by omega
  have e3 : 2 * K + K = 3 * K := by omega
  have e4 : 3 * K + K = 4 * K := by omega
  have e5 : 4 * K + K = 5 * K := by omega
  rw [e2] at h2; rw [e3] at h3; rw [e4] at h4; rw [e5] at h5
  rw [h1, h2, h3, h4, h5]

lemma sum_linear_block (K : ℕ) (A B : ℤ) :
    2 * (∑ i ∈ Finset.range K, (A - B * ((i : ℤ) + 1))) =
      2 * (K : ℤ) * A - B * (K : ℤ) * ((K : ℤ) + 1) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma sum_symm_Icc (N : ℕ) (f : ℤ → ℤ) (hf : ∀ z, f (-z) = f z) :
    ∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f z =
      f 0 + 2 * ∑ s ∈ Finset.Icc 1 N, f (s : ℤ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit_nat : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
        ih, hf, hsplit_nat, Finset.sum_insert (by simp)]
    ring

lemma sum_symm_Icc_erase_zero (N : ℕ) (f : ℤ → ℤ) (hf : ∀ z, f (-z) = f z) :
    ∑ z ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0, f z =
      2 * ∑ s ∈ Finset.Icc 1 N, f (s : ℤ) := by
  have hmem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp
  have := Finset.add_sum_erase _ f hmem
  rw [sum_symm_Icc N f hf] at this
  omega

lemma total_dual_sum (K : ℕ) :
    2 * (∑ s ∈ Finset.Icc 1 (5 * K), (25 * (K : ℤ) - uWt K (s : ℤ))) +
    (∑ y ∈ Finset.Icc (-((5 * K : ℕ) : ℤ)) ((5 * K : ℕ) : ℤ), rWt K y) +
    (∑ x ∈ (Finset.Icc (-((5 * K : ℕ) : ℤ)) ((5 * K : ℕ) : ℤ)).erase 0, cWt K x) +
    (∑ d ∈ Finset.Icc (-((5 * K : ℕ) : ℤ)) ((5 * K : ℕ) : ℤ), dWt K d) =
      245 * (K : ℤ) ^ 2 + 6 * (K : ℤ) := by
  rw [sum_symm_Icc (5 * K) (rWt K) (rWt_neg K),
      sum_symm_Icc_erase_zero (5 * K) (cWt K) (cWt_neg K),
      sum_symm_Icc (5 * K) (dWt K) (dWt_neg K)]
  have r0 : rWt K 0 = 19 * (K : ℤ) := by unfold rWt; rfl
  have d0 : dWt K 0 = 12 * (K : ℤ) := by unfold dWt iabs; omega
  rw [r0, d0]
  rw [sum_Icc_five_blocks K (fun s => 25 * (K : ℤ) - uWt K (s : ℤ)),
      sum_Icc_five_blocks K (fun s => rWt K (s : ℤ)),
      sum_Icc_five_blocks K (fun s => cWt K (s : ℤ)),
      sum_Icc_five_blocks K (fun s => dWt K (s : ℤ))]
  have u1 : ∀ i ∈ Finset.range K, 25 * (K : ℤ) - uWt K ((1 + i : ℕ) : ℤ) =
      (0 : ℤ) - (-7 : ℤ) * ((i : ℤ) + 1) := by
    intro i hi; rw [Finset.mem_range] at hi; unfold uWt iabs; push_cast; omega
  have u2 : ∀ i ∈ Finset.range K, 25 * (K : ℤ) - uWt K ((K + 1 + i : ℕ) : ℤ) =
      7 * (K : ℤ) - (-7 : ℤ) * ((i : ℤ) + 1) := by
    intro i hi; rw [Finset.mem_range] at hi; unfold uWt iabs; push_cast; omega
  have u3 : ∀ i ∈ Finset.range K, 25 * (K : ℤ) - uWt K ((2 * K + 1 + i : ℕ) : ℤ) =
      14 * (K : ℤ) - (-5 : ℤ) * ((i : ℤ) + 1) := by
    intro i hi; rw [Finset.mem_range] at hi; unfold uWt iabs; push_cast; omega
  have u4 : ∀ i ∈ Finset.range K, 25 * (K : ℤ) - uWt K ((3 * K + 1 + i : ℕ) : ℤ) =
      19 * (K : ℤ) - (-3 : ℤ) * ((i : ℤ) + 1) := by
    intro i hi; rw [Finset.mem_range] at hi; unfold uWt iabs; push_cast; omega
  have u5 : ∀ i ∈ Finset.range K, 25 * (K : ℤ) - uWt K ((4 * K + 1 + i : ℕ) : ℤ) =
      22 * (K : ℤ) - (-3 : ℤ) * ((i : ℤ) + 1) := by
    intro i hi; rw [Finset.mem_range] at hi; unfold uWt iabs; push_cast; omega
  have r1 : ∀ i ∈ Finset.range K, rWt K ((1 + i : ℕ) : ℤ) = 8 * (K : ℤ) - 5 * ((i : ℤ) + 1) := by
    intro i hi; rw [Finset.mem_range] at hi; unfold rWt iabs; push_cast; omega
  have r2 : ∀ i ∈ Finset.range K, rWt K ((K + 1 + i : ℕ) : ℤ) = 3 * (K : ℤ) - 3 * ((i : ℤ) + 1) := by
    intro i hi; rw [Finset.mem_range] at hi; unfold rWt iabs; push_cast; omega
  have r3 : ∀ i ∈ Finset.range K, rWt K ((2 * K + 1 + i : ℕ) : ℤ) = 0 := by
    intro i hi; rw [Finset.mem_range] at hi; unfold rWt iabs; push_cast; omega
  have r4 : ∀ i ∈ Finset.range K, rWt K ((3 * K + 1 + i : ℕ) : ℤ) = 0 := by
    intro i hi; rw [Finset.mem_range] at hi; unfold rWt iabs; push_cast; omega
  have r5 : ∀ i ∈ Finset.range K, rWt K ((4 * K + 1 + i : ℕ) : ℤ) = 0 := by
    intro i hi; rw [Finset.mem_range] at hi; unfold rWt iabs; push_cast; omega
  have c1 : ∀ i ∈ Finset.range K, cWt K ((1 + i : ℕ) : ℤ) = 30 * (K : ℤ) - 16 * ((i : ℤ) + 1) := by
    intro i hi; rw [Finset.mem_range] at hi; unfold cWt iabs; push_cast; omega
  have c2 : ∀ i ∈ Finset.range K, cWt K ((K + 1 + i : ℕ) : ℤ) = 14 * (K : ℤ) - 11 * ((i : ℤ) + 1) := by
    intro i hi; rw [Finset.mem_range] at hi; unfold cWt iabs; push_cast; omega
  have c3 : ∀ i ∈ Finset.range K, cWt K ((2 * K + 1 + i : ℕ) : ℤ) = 3 * (K : ℤ) - 3 * ((i : ℤ) + 1) := by
    intro i hi; rw [Finset.mem_range] at hi; unfold cWt iabs; push_cast; omega
  have c4 : ∀ i ∈ Finset.range K, cWt K ((3 * K + 1 + i : ℕ) : ℤ) = 0 := by
    intro i hi; rw [Finset.mem_range] at hi; unfold cWt iabs; push_cast; omega
  have c5 : ∀ i ∈ Finset.range K, cWt K ((4 * K + 1 + i : ℕ) : ℤ) = 0 := by
    intro i hi; rw [Finset.mem_range] at hi; unfold cWt iabs; push_cast; omega
  have d1 : ∀ i ∈ Finset.range K, dWt K ((1 + i : ℕ) : ℤ) = 12 * (K : ℤ) - 9 * ((i : ℤ) + 1) := by
    intro i hi; rw [Finset.mem_range] at hi; unfold dWt iabs; push_cast; omega
  have d2 : ∀ i ∈ Finset.range K, dWt K ((K + 1 + i : ℕ) : ℤ) = 3 * (K : ℤ) - 3 * ((i : ℤ) + 1) := by
    intro i hi; rw [Finset.mem_range] at hi; unfold dWt iabs; push_cast; omega
  have d3 : ∀ i ∈ Finset.range K, dWt K ((2 * K + 1 + i : ℕ) : ℤ) = 0 := by
    intro i hi; rw [Finset.mem_range] at hi; unfold dWt iabs; push_cast; omega
  have d4 : ∀ i ∈ Finset.range K, dWt K ((3 * K + 1 + i : ℕ) : ℤ) = 0 := by
    intro i hi; rw [Finset.mem_range] at hi; unfold dWt iabs; push_cast; omega
  have d5 : ∀ i ∈ Finset.range K, dWt K ((4 * K + 1 + i : ℕ) : ℤ) = 0 := by
    intro i hi; rw [Finset.mem_range] at hi; unfold dWt iabs; push_cast; omega
  rw [Finset.sum_congr rfl u1, Finset.sum_congr rfl u2, Finset.sum_congr rfl u3,
      Finset.sum_congr rfl u4, Finset.sum_congr rfl u5,
      Finset.sum_congr rfl r1, Finset.sum_congr rfl r2, Finset.sum_congr rfl r3,
      Finset.sum_congr rfl r4, Finset.sum_congr rfl r5,
      Finset.sum_congr rfl c1, Finset.sum_congr rfl c2, Finset.sum_congr rfl c3,
      Finset.sum_congr rfl c4, Finset.sum_congr rfl c5,
      Finset.sum_congr rfl d1, Finset.sum_congr rfl d2, Finset.sum_congr rfl d3,
      Finset.sum_congr rfl d4, Finset.sum_congr rfl d5]
  simp only [Finset.sum_const_zero, add_zero]
  repeat rw [mul_add]
  rw [sum_linear_block K 0 (-7),
      sum_linear_block K (7 * (K : ℤ)) (-7),
      sum_linear_block K (14 * (K : ℤ)) (-5),
      sum_linear_block K (19 * (K : ℤ)) (-3),
      sum_linear_block K (22 * (K : ℤ)) (-3),
      sum_linear_block K (8 * (K : ℤ)) 5,
      sum_linear_block K (3 * (K : ℤ)) 3,
      sum_linear_block K (30 * (K : ℤ)) 16,
      sum_linear_block K (14 * (K : ℤ)) 11,
      sum_linear_block K (12 * (K : ℤ)) 9]
  ring

/-! ### Section 5: Double-Counting Contradiction & Main Theorem -/

lemma fiber_sum_le_three (K : ℕ) {x y : ℤ} (hx : x ≠ 0) {S : Finset ℤ}
    (hS : ∀ Y ∈ S, semiBlocks x y Y) :
    ∑ Y ∈ S, uWt K Y ≤
      (if semiBlocks x y y then uWt K y else 0) +
      (if semiBlocks x y (y - x) then uWt K (y - x) else 0) +
      (if semiBlocks x y (y + x) then uWt K (y + x) else 0) := by
  let C : Finset ℤ := ({y, y - x, y + x} : Finset ℤ).filter (fun Y => semiBlocks x y Y)
  have hsub : S ⊆ C := by
    intro Y hY
    have hsb := hS Y hY
    rw [Finset.mem_filter]
    refine ⟨?_, hsb⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    unfold semiBlocks at hsb
    rcases hsb with ⟨rfl, _⟩ | ⟨h1 | h2, _, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  calc ∑ Y ∈ S, uWt K Y
    _ ≤ ∑ Y ∈ C, uWt K Y := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun Y _ _ => uWt_nonneg K Y)
    _ = ∑ Y ∈ ({y, y - x, y + x} : Finset ℤ), (if semiBlocks x y Y then uWt K Y else 0) := by
        rw [Finset.sum_filter]
    _ = (if semiBlocks x y y then uWt K y else 0) +
        (if semiBlocks x y (y - x) then uWt K (y - x) else 0) +
        (if semiBlocks x y (y + x) then uWt K (y + x) else 0) := by
        rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
            Finset.sum_singleton, add_assoc]

lemma sum_queens_le_lines {m : ℕ} (K : ℕ) (J : Finset ℕ)
    (hJ_m : ∀ j ∈ J, v j = m) (hJ_y0 : ∀ j ∈ J, (pos j).2 ≠ 0) :
    ∑ j ∈ J, (rWt K (pos j).1 + cWt K (pos j).2 + dWt K ((pos j).1 + (pos j).2)) ≤
      (∑ x ∈ Finset.Icc (-((5 * K : ℕ) : ℤ)) ((5 * K : ℕ) : ℤ), rWt K x) +
      (∑ y ∈ (Finset.Icc (-((5 * K : ℕ) : ℤ)) ((5 * K : ℕ) : ℤ)).erase 0, cWt K y) +
      (∑ d ∈ Finset.Icc (-((5 * K : ℕ) : ℤ)) ((5 * K : ℕ) : ℤ), dWt K d) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hR : ∑ j ∈ J, rWt K (pos j).1 ≤
      ∑ x ∈ Finset.Icc (-((5 * K : ℕ) : ℤ)) ((5 * K : ℕ) : ℤ), rWt K x := by
    let JR := J.filter (fun j => iabs (pos j).1 ≤ ((5 * K : ℕ) : ℤ))
    have heq : ∑ j ∈ J, rWt K (pos j).1 = ∑ j ∈ JR, rWt K (pos j).1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hle
      · rfl
      · unfold rWt iabs at *; omega
    have hinj : Set.InjOn (fun j => (pos j).1) JR := by
      intro i hi j hj hij
      by_contra hne
      have hiJ := (Finset.mem_filter.«mp» hi).1
      have hjJ := (Finset.mem_filter.«mp» hj).1
      have := v_ne_of_sameLine hne (Or.inl hij)
      rw [hJ_m i hiJ, hJ_m j hjJ] at this
      exact this rfl
    have hsub : JR.image (fun j => (pos j).1) ⊆ Finset.Icc (-((5 * K : ℕ) : ℤ)) ((5 * K : ℕ) : ℤ) := by
      intro x hx
      rcases Finset.mem_image.«mp» hx with ⟨j, hj, rfl⟩
      have hle := (Finset.mem_filter.«mp» hj).2
      rw [Finset.mem_Icc]
      unfold iabs at hle; omega
    rw [heq, ← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => rWt_nonneg K x)
  have hC : ∑ j ∈ J, cWt K (pos j).2 ≤
      ∑ y ∈ (Finset.Icc (-((5 * K : ℕ) : ℤ)) ((5 * K : ℕ) : ℤ)).erase 0, cWt K y := by
    let JC := J.filter (fun j => iabs (pos j).2 ≤ ((5 * K : ℕ) : ℤ))
    have heq : ∑ j ∈ J, cWt K (pos j).2 = ∑ j ∈ JC, cWt K (pos j).2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hle
      · rfl
      · unfold cWt iabs at *; omega
    have hinj : Set.InjOn (fun j => (pos j).2) JC := by
      intro i hi j hj hij
      by_contra hne
      have hiJ := (Finset.mem_filter.«mp» hi).1
      have hjJ := (Finset.mem_filter.«mp» hj).1
      have := v_ne_of_sameLine hne (Or.inr (Or.inl hij))
      rw [hJ_m i hiJ, hJ_m j hjJ] at this
      exact this rfl
    have hsub : JC.image (fun j => (pos j).2) ⊆
        (Finset.Icc (-((5 * K : ℕ) : ℤ)) ((5 * K : ℕ) : ℤ)).erase 0 := by
      intro y hy
      rcases Finset.mem_image.«mp» hy with ⟨j, hj, rfl⟩
      have hjJ := (Finset.mem_filter.«mp» hj).1
      have hle := (Finset.mem_filter.«mp» hj).2
      rw [Finset.mem_erase, Finset.mem_Icc]
      unfold iabs at hle
      exact ⟨hJ_y0 j hjJ, by omega, by omega⟩
    rw [heq, ← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => cWt_nonneg K y)
  have hD : ∑ j ∈ J, dWt K ((pos j).1 + (pos j).2) ≤
      ∑ d ∈ Finset.Icc (-((5 * K : ℕ) : ℤ)) ((5 * K : ℕ) : ℤ), dWt K d := by
    let JD := J.filter (fun j => iabs ((pos j).1 + (pos j).2) ≤ ((5 * K : ℕ) : ℤ))
    have heq : ∑ j ∈ J, dWt K ((pos j).1 + (pos j).2) = ∑ j ∈ JD, dWt K ((pos j).1 + (pos j).2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hle
      · rfl
      · unfold dWt iabs at *; omega
    have hinj : Set.InjOn (fun j => (pos j).1 + (pos j).2) JD := by
      intro i hi j hj hij
      by_contra hne
      have hiJ := (Finset.mem_filter.«mp» hi).1
      have hjJ := (Finset.mem_filter.«mp» hj).1
      have := v_ne_of_sameLine hne (Or.inr (Or.inr (Or.inr hij)))
      rw [hJ_m i hiJ, hJ_m j hjJ] at this
      exact this rfl
    have hsub : JD.image (fun j => (pos j).1 + (pos j).2) ⊆
        Finset.Icc (-((5 * K : ℕ) : ℤ)) ((5 * K : ℕ) : ℤ) := by
      intro d hd
      rcases Finset.mem_image.«mp» hd with ⟨j, hj, rfl⟩
      have hle := (Finset.mem_filter.«mp» hj).2
      rw [Finset.mem_Icc]
      unfold iabs at hle; omega
    rw [heq, ← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => dWt_nonneg K d)
  omega

lemma exists_axis_occurrence : ∀ m : ℕ, 0 < m → ∃ i : ℕ, (pos i).2 = 0 ∧ v i = m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_contra hmiss
    have hmiss' : ∀ i : ℕ, (pos i).2 = 0 → v i ≠ m := fun i hy0 hv => hmiss ⟨i, hy0, hv⟩
    let idxSmall : ℕ → ℕ := fun r =>
      if hr : 0 < r ∧ r < m then Classical.choose (ih r hr.2 hr.1) else 0
    have hSmall_spec : ∀ r, 0 < r → r < m → (pos (idxSmall r)).2 = 0 ∧ v (idxSmall r) = r := by
      intro r hr0 hrm
      have hcond : 0 < r ∧ r < m := ⟨hr0, hrm⟩
      simp only [idxSmall, dif_pos hcond]
      exact Classical.choose_spec (ih r hrm hr0)
    let Y₀ : ℕ := 1 + ∑ r ∈ Finset.range m, idxSmall r
    have hY0_ge : ∀ r, 0 < r → r < m → idxSmall r < Y₀ := by
      intro r hr0 hrm
      have hmem : r ∈ Finset.range m := Finset.mem_range.mpr hrm
      have hle : idxSmall r ≤ ∑ x ∈ Finset.range m, idxSmall x :=
        Finset.single_le_sum (fun _ _ => Nat.«zero_le» _) hmem
      omega
    let K : ℕ := 10 * Y₀ + 2
    let idxMax : ℕ := idxWest (5 * K) + 1
    let J : Finset ℕ := (Finset.range idxMax).filter (fun j => v j = m)
    have hJ_m : ∀ j ∈ J, v j = m := fun j hj => (Finset.mem_filter.«mp» hj).2
    have hJ_y0 : ∀ j ∈ J, (pos j).2 ≠ 0 := fun j hj h0 => hmiss' j h0 (hJ_m j hj)
    let posTargets : Finset ℤ := (Finset.Icc (Y₀ + 1) (5 * K)).image (fun s : ℕ => (s : ℤ))
    let negTargets : Finset ℤ := (Finset.Icc (Y₀ + 1) (5 * K)).image (fun s : ℕ => -(s : ℤ))
    let T_act : Finset ℤ := posTargets ∪ negTargets
    have hdisj_pn : Disjoint posTargets negTargets := by
      rw [Finset.disjoint_left]
      intro X h1 h2
      rcases Finset.mem_image.«mp» h1 with ⟨s1, hs1, rfl⟩
      rcases Finset.mem_image.«mp» h2 with ⟨s2, hs2, heq⟩
      rw [Finset.mem_Icc] at hs1 hs2
      omega
    have h_blocked : ∀ X ∈ T_act, ∃ j ∈ J, semiBlocks (-(pos j).2) (pos j).1 X := by
      intro X hX
      rcases Finset.mem_union.«mp» hX with hposT | hnegT
      · rcases Finset.mem_image.«mp» hposT with ⟨s, hs, rfl⟩
        rw [Finset.mem_Icc] at hs
        have hs1 : 1 ≤ s := by omega
        have hp_pos : pos (idxEast s) = ((s : ℤ), 0) := pos_idxEast hs1
        have hidx_gt : Y₀ ≤ idxEast s := by
          unfold idxEast
          have : 4 * s ≤ 4 * s * s := Nat.le_mul_of_pos_right (4 * s) hs1
          omega
        have hm_lt : m < v (idxEast s) := by
          have hv0 : 0 < v (idxEast s) := v_pos (idxEast s)
          have hne_m : v (idxEast s) ≠ m := hmiss' (idxEast s) (by rw [hp_pos])
          by_contra hle
          have hlt_m : v (idxEast s) < m := by omega
          rcases hSmall_spec (v (idxEast s)) hv0 hlt_m with ⟨hy0, hv_eq⟩
          have hij_lt : idxSmall (v (idxEast s)) < idxEast s :=
            lt_of_lt_of_le (hY0_ge _ hv0 hlt_m) hidx_gt
          have hsl : SameLine (pos (idxSmall (v (idxEast s)))) (pos (idxEast s)) :=
            Or.inr (Or.inl (by rw [hy0, hp_pos]))
          exact v_ne_of_lt hij_lt hsl hv_eq
        obtain ⟨j, hj_lt, hsl, hvj⟩ := exists_blocker hm hm_lt
        have hj_in_J : j ∈ J := by
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, hvj⟩
          have hss : 4 * s * s ≤ 4 * (5 * K) * (5 * K) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hs.2) hs.2
          have hidx_le : idxEast s ≤ idxWest (5 * K) := by unfold idxEast idxWest; omega
          change j < idxWest (5 * K) + 1; omega
        refine ⟨j, hj_in_J, ?_⟩
        have hy0 : (pos j).2 ≠ 0 := hJ_y0 j hj_in_J
        rcases pos_lt_idxEast hs1 hj_lt with ⟨hax, hay, hcol⟩
        have hs_iabs : iabs (s : ℤ) = (s : ℤ) := iabs_of_nonneg (by omega)
        have hay' : iabs (-(pos j).2) ≤ (s : ℤ) := by rw [iabs_neg]; exact hay
        rw [hp_pos] at hsl
        unfold SameLine at hsl
        unfold semiBlocks
        rcases hsl with h1 | h2 | h3 | h4
        · dsimp only at h1
          rcases hcol h1 with ⟨hy_lo, hy_hi⟩
          left; refine ⟨h1, Or.inl ⟨by omega, by omega, by omega⟩⟩
        · exact absurd h2 hy0
        · right; refine ⟨Or.inr (by dsimp only at h3; omega), ?_, ?_⟩
          · rwa [hs_iabs]
          · rwa [hs_iabs]
        · right; refine ⟨Or.inl (by dsimp only at h4; omega), ?_, ?_⟩
          · rwa [hs_iabs]
          · rwa [hs_iabs]
      · rcases Finset.mem_image.«mp» hnegT with ⟨s, hs, rfl⟩
        rw [Finset.mem_Icc] at hs
        have hs1 : 1 ≤ s := by omega
        have hp_neg : pos (idxWest s) = (-(s : ℤ), 0) := pos_idxWest hs1
        have hidx_gt : Y₀ ≤ idxWest s := by unfold idxWest; omega
        have hm_lt : m < v (idxWest s) := by
          have hv0 : 0 < v (idxWest s) := v_pos (idxWest s)
          have hne_m : v (idxWest s) ≠ m := hmiss' (idxWest s) (by rw [hp_neg])
          by_contra hle
          have hlt_m : v (idxWest s) < m := by omega
          rcases hSmall_spec (v (idxWest s)) hv0 hlt_m with ⟨hy0, hv_eq⟩
          have hij_lt : idxSmall (v (idxWest s)) < idxWest s :=
            lt_of_lt_of_le (hY0_ge _ hv0 hlt_m) hidx_gt
          have hsl : SameLine (pos (idxSmall (v (idxWest s)))) (pos (idxWest s)) :=
            Or.inr (Or.inl (by rw [hy0, hp_neg]))
          exact v_ne_of_lt hij_lt hsl hv_eq
        obtain ⟨j, hj_lt, hsl, hvj⟩ := exists_blocker hm hm_lt
        have hj_in_J : j ∈ J := by
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, hvj⟩
          have hss : 4 * s * s ≤ 4 * (5 * K) * (5 * K) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hs.2) hs.2
          have hidx_le : idxWest s ≤ idxWest (5 * K) := by
            unfold idxWest
            have := hs.2
            omega
          change j < idxWest (5 * K) + 1; omega
        refine ⟨j, hj_in_J, ?_⟩
        have hy0 : (pos j).2 ≠ 0 := hJ_y0 j hj_in_J
        rcases pos_lt_idxWest hs1 hj_lt with ⟨hax, hay, hcol⟩
        have hs_iabs : iabs (-(s : ℤ)) = (s : ℤ) := by rw [iabs_neg]; exact iabs_of_nonneg (by omega)
        have hay' : iabs (-(pos j).2) ≤ (s : ℤ) := by rw [iabs_neg]; exact hay
        rw [hp_neg] at hsl
        unfold SameLine at hsl
        unfold semiBlocks
        rcases hsl with h1 | h2 | h3 | h4
        · dsimp only at h1
          rcases hcol h1 with ⟨hy_lo, hy_hi⟩
          left; refine ⟨h1, Or.inr ⟨by omega, by omega, by omega⟩⟩
        · exact absurd h2 hy0
        · right; refine ⟨Or.inr (by dsimp only at h3; omega), ?_, ?_⟩
          · rwa [hs_iabs]
          · rwa [hs_iabs]
        · right; refine ⟨Or.inl (by dsimp only at h4; omega), ?_, ?_⟩
          · rwa [hs_iabs]
          · rwa [hs_iabs]
    let f : ℤ → ℕ := fun X =>
      if h : X ∈ T_act then Classical.choose (h_blocked X h) else 0
    have hf_mem : ∀ X ∈ T_act, f X ∈ J := by
      intro X hX; simp only [f, dif_pos hX]; exact (Classical.choose_spec (h_blocked X hX)).1
    have hf_sb : ∀ X ∈ T_act, semiBlocks (-(pos (f X)).2) (pos (f X)).1 X := by
      intro X hX; simp only [f, dif_pos hX]; exact (Classical.choose_spec (h_blocked X hX)).2
    have hsum_U : ∑ X ∈ T_act, uWt K X ≤
        ∑ j ∈ J, (rWt K (pos j).1 + cWt K (pos j).2 + dWt K ((pos j).1 + (pos j).2)) := by
      rw [← Finset.sum_fiberwise_of_maps_to hf_mem]
      refine Finset.sum_le_sum fun j hj => ?_
      have hy0 : (pos j).2 ≠ 0 := hJ_y0 j hj
      have hny0 : -(pos j).2 ≠ 0 := by omega
      have hfib : ∀ X ∈ T_act.filter (fun X => f X = j), semiBlocks (-(pos j).2) (pos j).1 X := by
        intro X hXf
        rcases Finset.mem_filter.«mp» hXf with ⟨hXt, rfl⟩
        exact hf_sb X hXt
      have hdom := le_trans (fiber_sum_le_three K hny0 hfib) (pointwise_dominance K hny0)
      have heq_wt : rWt K (pos j).1 + cWt K (-(pos j).2) + dWt K (-(pos j).2 - (pos j).1) =
          rWt K (pos j).1 + cWt K (pos j).2 + dWt K ((pos j).1 + (pos j).2) := by
        have hd : -(pos j).2 - (pos j).1 = -((pos j).1 + (pos j).2) := by ring
        rw [cWt_neg, hd, dWt_neg]
      rwa [heq_wt] at hdom
    have h_pos_inj : Function.Injective (fun s : ℕ => (s : ℤ)) := fun _ _ h => Int.ofNat.inj h
    have h_neg_inj : Function.Injective (fun s : ℕ => -(s : ℤ)) := by
      intro a b h; dsimp at h; omega
    have hT_act_sum : ∑ X ∈ T_act, (25 * (K : ℤ) - uWt K X) ≤
        2 * ∑ s ∈ Finset.Icc 1 (5 * K), (25 * (K : ℤ) - uWt K (s : ℤ)) := by
      rw [Finset.sum_union hdisj_pn,
          Finset.sum_image (fun a _ b _ h => h_pos_inj h),
          Finset.sum_image (fun a _ b _ h => h_neg_inj h)]
      have hneg_eq : ∑ s ∈ Finset.Icc (Y₀ + 1) (5 * K), (25 * (K : ℤ) - uWt K (-(s : ℤ))) =
          ∑ s ∈ Finset.Icc (Y₀ + 1) (5 * K), (25 * (K : ℤ) - uWt K (s : ℤ)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [uWt_neg]
      rw [hneg_eq, ← two_mul]
      have hsub_Icc : Finset.Icc (Y₀ + 1) (5 * K) ⊆ Finset.Icc 1 (5 * K) := by
        intro s hs; rw [Finset.mem_Icc] at hs ⊢; omega
      have hle_sum : ∑ s ∈ Finset.Icc (Y₀ + 1) (5 * K), (25 * (K : ℤ) - uWt K (s : ℤ)) ≤
          ∑ s ∈ Finset.Icc 1 (5 * K), (25 * (K : ℤ) - uWt K (s : ℤ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun s _ _ => by
          have := uWt_le_cap K (s : ℤ); omega)
      omega
    have hcard_T : T_act.card = 2 * (5 * K - Y₀) := by
      change (posTargets ∪ negTargets).card = _
      rw [Finset.card_union_of_disjoint hdisj_pn]
      dsimp only [posTargets, negTargets]
      rw [Finset.card_image_of_injective _ h_pos_inj,
          Finset.card_image_of_injective _ h_neg_inj,
          Nat.card_Icc]
      omega
    have h_lhs : 2 * ((5 * (K : ℤ)) - (Y₀ : ℤ)) * (25 * (K : ℤ)) =
        ∑ X ∈ T_act, uWt K X + ∑ X ∈ T_act, (25 * (K : ℤ) - uWt K X) := by
      rw [← Finset.sum_add_distrib]
      have hconst : ∀ X ∈ T_act, uWt K X + (25 * (K : ℤ) - uWt K X) = 25 * (K : ℤ) :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_T, nsmul_eq_mul]
      have hle_YK : Y₀ ≤ 5 * K := by change Y₀ ≤ 5 * (10 * Y₀ + 2); omega
      push_cast [hle_YK]
      ring
    have h_q := sum_queens_le_lines K J hJ_m hJ_y0
    have h_tot := total_dual_sum K
    have h_ineq : 2 * ((5 * (K : ℤ)) - (Y₀ : ℤ)) * (25 * (K : ℤ)) ≤
        245 * (K : ℤ) ^ 2 + 6 * (K : ℤ) := by omega
    have hK_eq : (K : ℤ) = 10 * (Y₀ : ℤ) + 2 := by change ((10 * Y₀ + 2 : ℕ) : ℤ) = _; push_cast; rfl
    rw [hK_eq] at h_ineq
    have hgap : 2 * (5 * (10 * (Y₀ : ℤ) + 2) - (Y₀ : ℤ)) * (25 * (10 * (Y₀ : ℤ) + 2)) -
        (245 * (10 * (Y₀ : ℤ) + 2) ^ 2 + 6 * (10 * (Y₀ : ℤ) + 2)) =
          40 * (Y₀ : ℤ) + 8 := by ring
    omega

theorem main_proof : ∀ m : ℕ, 0 < m → ∃! k : ℕ, (pos k).2 = 0 ∧ v k = m := by
  intro m hm
  obtain ⟨i, hy0, hvi⟩ := exists_axis_occurrence m hm
  refine ⟨i, ⟨hy0, hvi⟩, ?_⟩
  intro j ⟨hjy0, hvj⟩
  by_contra hne
  have hsl : SameLine (pos j) (pos i) := Or.inr (Or.inl (by rw [hjy0, hy0]))
  exact v_ne_of_sameLine hne hsl (hvj.trans hvi.symm)

end OMA.Proof_oeis_a275877

theorem OMA.solution : type_of% @OMA.S_oeis_a275877.main :=
  OMA.Proof_oeis_a275877.main_proof
