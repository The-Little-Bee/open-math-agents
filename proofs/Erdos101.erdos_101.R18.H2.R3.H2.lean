import OMAReductions.R_Erdos101_erdos_101_R18_H2_R3
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R18.H2.R3.H2`

Bounding the four-tuple count by the second vertex `b ∈ S`: each vertex `b`
with degree below `t * |S|` contributes at most `t * |S|^3` tuples, while each
high-degree vertex contributes at most `|S|^3` tuples.
-/

-- Credit: @NOELOO6

open EuclideanGeometry

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R18_H2_R3.H2 := by
  classical
  intro t ht S
  let adj : ℝ² → ℝ² → Prop :=
    fun a b => a ≠ b ∧ line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²)
  let deg : ℝ² → ℕ := fun b => (S.filter (fun a => adj a b)).card
  let High : Finset ℝ² := S.filter (fun b => t * (S.card : ℝ) ≤ (deg b : ℝ))
  let T : Finset (ℝ² × ℝ² × ℝ² × ℝ²) :=
    (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q => adj q.1 q.2.1)
  have hsub :
      (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
        let (a, b, c', d) := q
        a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
        line[ℝ, b, c'] ≠ line[ℝ, c', d]) ⊆ T := by
    intro q hq
    obtain ⟨hqS, h1, _, _, h4, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqS, h1, h4⟩
  have hT_card : T.card = (∑ b ∈ S, deg b) * S.card ^ 2 := by
    dsimp only [T]
    rw [Finset.card_filter, Finset.sum_product]
    have h1 : ∀ a ∈ S,
        ∑ p ∈ S ×ˢ S ×ˢ S, (if adj a p.1 then 1 else 0) =
          (∑ b ∈ S, if adj a b then 1 else 0) * S.card ^ 2 := by
      intro a _
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_product]
      by_cases h : adj a b <;> simp [h, sq]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun b _ => (Finset.card_filter _ _).symm
  have hdeg_le : ∀ b ∈ S, (deg b : ℝ) ≤ t * (S.card : ℝ) + if b ∈ High then (S.card : ℝ) else 0 := by
    intro b hb
    by_cases hhi : b ∈ High
    · rw [if_pos hhi]
      have hle : (deg b : ℝ) ≤ (S.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      have htS : 0 ≤ t * (S.card : ℝ) := mul_nonneg (le_of_lt ht) (Nat.cast_nonneg _)
      linarith
    · rw [if_neg hhi, add_zero]
      have hlt : (deg b : ℝ) < t * (S.card : ℝ) := by
        by_contra hge
        push Not at hge
        exact hhi (Finset.mem_filter.mpr ⟨hb, hge⟩)
      exact le_of_lt hlt
  have hsum_deg :
      ∑ b ∈ S, (deg b : ℝ) ≤ t * (S.card : ℝ) ^ 2 + (High.card : ℝ) * (S.card : ℝ) := by
    calc
      ∑ b ∈ S, (deg b : ℝ)
          ≤ ∑ b ∈ S, (t * (S.card : ℝ) + if b ∈ High then (S.card : ℝ) else 0) :=
            Finset.sum_le_sum hdeg_le
      _ = (∑ _b ∈ S, t * (S.card : ℝ)) + ∑ b ∈ S, if b ∈ High then (S.card : ℝ) else 0 :=
            Finset.sum_add_distrib
      _ = t * (S.card : ℝ) ^ 2 + (High.card : ℝ) * (S.card : ℝ) := by
            have hleft : (∑ _b ∈ S, t * (S.card : ℝ)) = t * (S.card : ℝ) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
            have hright : (∑ b ∈ S, if b ∈ High then (S.card : ℝ) else 0) =
                (High.card : ℝ) * (S.card : ℝ) := by
              have hfilt : S.filter (fun b => b ∈ High) = High := by
                ext b
                simp only [Finset.mem_filter, and_iff_right_iff_imp]
                exact fun hb => (Finset.mem_filter.mp hb).1
              rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
            rw [hleft, hright]
  have hle_T : (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d])).card : ℝ) ≤ (T.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hTR : (T.card : ℝ) = (∑ b ∈ S, (deg b : ℝ)) * (S.card : ℝ) ^ 2 := by
    rw [hT_card, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow]
  have hmul := mul_le_mul_of_nonneg_right hsum_deg (sq_nonneg (S.card : ℝ))
  nlinarith
