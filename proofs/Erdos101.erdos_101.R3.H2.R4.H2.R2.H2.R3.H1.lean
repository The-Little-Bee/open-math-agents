import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R3

/-!
Double-counting proof of `Erdos101.erdos_101.R3.H2.R4.H2.R2.H2.R3.H1`:
four-point lines in `W` whose witness lines share an anchor in `B` have vanishing
density compared to `|W|^2`.
-/

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R3.H1 := by
  classical
  intro K ε hε
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (16 * (K : ℝ) ^ 3 / ε ^ 2 + 1)
  refine ⟨N, ?_⟩
  intro W B hNW _disj _noncoll hB f g hfg
  let A_set : Set (AffineSubspace ℝ ℝ²) := linesWithPointsFor 4 (W : Set ℝ²)
  let Good_set : Set (AffineSubspace ℝ ℝ²) :=
    {L ∈ A_set | ∀ p ∈ W, p ∈ L → ∀ q ∈ W, q ∈ L → p ≠ q → ∀ b ∈ B,
      (b ∈ f p ∨ b ∈ g p) → b ∉ f q ∧ b ∉ g q}
  let Wb (b : ℝ²) : Finset ℝ² := W.filter fun p => b ∈ f p ∨ b ∈ g p
  let Bad_fin : Finset (AffineSubspace ℝ ℝ²) :=
    B.biUnion fun b => (Wb b ×ˢ Wb b).image fun pq => line[ℝ, pq.1, pq.2]
  have hA_fin : A_set.Finite := by
    have hsub : A_set ⊆ ((W ×ˢ W).image fun pq => line[ℝ, pq.1, pq.2] : Set _) := by
      rintro L ⟨⟨u, hu, v, hv, _, rfl⟩, _⟩
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩)
    exact (Finset.finite_toSet _).subset hsub
  have hGood_fin : Good_set.Finite := hA_fin.subset fun _ h => h.1
  have hBad_sub : A_set ⊆ Good_set ∪ (Bad_fin : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hLA
    by_cases hG : L ∈ Good_set
    · exact Or.inl hG
    · right
      have hnot : ¬ ∀ p ∈ W, p ∈ L → ∀ q ∈ W, q ∈ L → p ≠ q → ∀ b ∈ B,
          (b ∈ f p ∨ b ∈ g p) → b ∉ f q ∧ b ∉ g q := by
        intro h
        exact hG ⟨hLA, h⟩
      push Not at hnot
      obtain ⟨p, hpW, hpL, q, hqW, hqL, hpq, b, hbB, hbp, hbq⟩ := hnot
      have hbq' : b ∈ f q ∨ b ∈ g q := if h : b ∈ f q then Or.inl h else Or.inr (hbq h)
      obtain ⟨⟨u, _, v, _, _, rfl⟩, _⟩ := hLA
      have hLpq : line[ℝ, p, q] = line[ℝ, u, v] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq
      refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨b, hbB, ?_⟩)
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨?_, ?_⟩, hLpq⟩
      · exact Finset.mem_filter.mpr ⟨hpW, hbp⟩
      · exact Finset.mem_filter.mpr ⟨hqW, hbq'⟩
  have hncard_le : A_set.ncard ≤ Good_set.ncard + Bad_fin.card := by
    calc A_set.ncard
        ≤ (Good_set ∪ (Bad_fin : Set (AffineSubspace ℝ ℝ²))).ncard :=
          Set.ncard_le_ncard hBad_sub (hGood_fin.union (Finset.finite_toSet _))
      _ ≤ Good_set.ncard + (Bad_fin : Set (AffineSubspace ℝ ℝ²)).ncard :=
          Set.ncard_union_le Good_set (Bad_fin : Set _)
      _ = Good_set.ncard + Bad_fin.card := by simp
  have hWb_le : ∀ b ∈ B, (Wb b).card ≤ 2 * B.card := by
    intro b hbB
    let Mb : Finset (AffineSubspace ℝ ℝ²) :=
      (B.image fun b' => line[ℝ, b, b']).filter fun M => (W.filter fun q => q ∈ M).card ≤ 2
    have hWb_sub : Wb b ⊆ Mb.biUnion fun M => W.filter fun q => q ∈ M := by
      intro p hpWb
      obtain ⟨hpW, hbp⟩ := Finset.mem_filter.mp hpWb
      have hmem : ∀ M ∈ ({f p, g p} : Finset (AffineSubspace ℝ ℝ²)), b ∈ M →
          M ∈ Mb ∧ p ∈ W.filter fun q => q ∈ M := by
        intro M hM hbM
        obtain ⟨hpM, ⟨a, haB, a', ha'B, haa', rfl⟩, hW2⟩ := hfg p hpW M hM
        have hb'_ex : ∃ b' ∈ B, b ≠ b' ∧ line[ℝ, b, b'] = line[ℝ, a, a'] := by
          by_cases hba : b = a
          · exact ⟨a', ha'B, hba ▸ haa',
              affineSpan_pair_eq_of_mem_of_mem_of_ne
                hbM (right_mem_affineSpan_pair ℝ a a') (hba ▸ haa')⟩
          · exact ⟨a, haB, hba,
              affineSpan_pair_eq_of_mem_of_mem_of_ne
                hbM (left_mem_affineSpan_pair ℝ a a') hba⟩
        obtain ⟨b', hb'B, _, hb'eq⟩ := hb'_ex
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b', hb'B, hb'eq⟩, hW2⟩,
          Finset.mem_filter.mpr ⟨hpW, hpM⟩⟩
      rcases hbp with hbf | hbg
      · obtain ⟨h1, h2⟩ := hmem (f p) (Finset.mem_insert_self _ _) hbf
        exact Finset.mem_biUnion.mpr ⟨f p, h1, h2⟩
      · obtain ⟨h1, h2⟩ := hmem (g p) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hbg
        exact Finset.mem_biUnion.mpr ⟨g p, h1, h2⟩
    calc (Wb b).card
        ≤ (Mb.biUnion fun M => W.filter fun q => q ∈ M).card := Finset.card_le_card hWb_sub
      _ ≤ ∑ M ∈ Mb, (W.filter fun q => q ∈ M).card := Finset.card_biUnion_le
      _ ≤ ∑ _M ∈ Mb, 2 := Finset.sum_le_sum fun M hM => (Finset.mem_filter.mp hM).2
      _ = Mb.card * 2 := by simp
      _ ≤ B.card * 2 := Nat.mul_le_mul_right 2
          ((Finset.card_filter_le _ _).trans Finset.card_image_le)
      _ = 2 * B.card := mul_comm _ _
  have hBad_le : Bad_fin.card ≤ 4 * B.card ^ 3 := by
    calc Bad_fin.card
        ≤ ∑ b ∈ B, ((Wb b ×ˢ Wb b).image fun pq => line[ℝ, pq.1, pq.2]).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ b ∈ B, (Wb b ×ˢ Wb b).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = ∑ b ∈ B, (Wb b).card * (Wb b).card := by simp [Finset.card_product]
      _ ≤ ∑ _b ∈ B, (2 * B.card) * (2 * B.card) :=
          Finset.sum_le_sum fun b hb => Nat.mul_le_mul (hWb_le b hb) (hWb_le b hb)
      _ = 4 * B.card ^ 3 := by
          simp [Finset.sum_const]
          ring
  have hN_pos : 0 < (W.card : ℝ) := by
    have h1 : (1 : ℝ) < N := by
      have : 0 ≤ 16 * (K : ℝ) ^ 3 / ε ^ 2 := by positivity
      linarith
    have : (N : ℝ) ≤ W.card := by exact_mod_cast hNW
    linarith
  have hBad_real : (Bad_fin.card : ℝ) ≤ ε * (W.card : ℝ) ^ 2 := by
    have hBad_c : (Bad_fin.card : ℝ) ≤ 4 * (B.card : ℝ) ^ 3 := by exact_mod_cast hBad_le
    have hB_r : (B.card : ℝ) ^ 2 ≤ (K : ℝ) * (W.card : ℝ) := by exact_mod_cast hB
    have hNW_r : (N : ℝ) ≤ W.card := by exact_mod_cast hNW
    have hK_ineq : 16 * (K : ℝ) ^ 3 < ε ^ 2 * (W.card : ℝ) := by
      have h1 : 16 * (K : ℝ) ^ 3 / ε ^ 2 < N := by linarith
      have h2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp h1
      nlinarith [sq_pos_of_pos hε]
    have hsq : (4 * (B.card : ℝ) ^ 3) ^ 2 < (ε * (W.card : ℝ) ^ 2) ^ 2 := by
      calc (4 * (B.card : ℝ) ^ 3) ^ 2
          = 16 * ((B.card : ℝ) ^ 2) ^ 3 := by ring
        _ ≤ 16 * ((K : ℝ) * (W.card : ℝ)) ^ 3 := by gcongr
        _ = (16 * (K : ℝ) ^ 3) * (W.card : ℝ) ^ 3 := by ring
        _ < (ε ^ 2 * (W.card : ℝ)) * (W.card : ℝ) ^ 3 :=
            mul_lt_mul_of_pos_right hK_ineq (pow_pos hN_pos 3)
        _ = (ε * (W.card : ℝ) ^ 2) ^ 2 := by ring
    have hlt : 4 * (B.card : ℝ) ^ 3 < ε * (W.card : ℝ) ^ 2 := by
      nlinarith [show 0 ≤ 4 * (B.card : ℝ) ^ 3 by positivity,
        show 0 ≤ ε * (W.card : ℝ) ^ 2 by positivity]
    exact hBad_c.trans hlt.le
  have hncard_r : (A_set.ncard : ℝ) ≤ Good_set.ncard + Bad_fin.card := by
    exact_mod_cast hncard_le
  exact hncard_r.trans (add_le_add le_rfl hBad_real)
