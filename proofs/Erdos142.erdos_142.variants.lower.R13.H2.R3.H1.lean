import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R3
import Mathlib

/-!
# Step: gluing progression-free sets that live in separated windows

Let `S n` be `k`-AP-free (`k ≥ 3`) with every element in a window `(4 · 4^j, 5 · 4^j]` of some scale
`j ∈ [b n, 2 b n)`, and `n ≤ b n`. Then some `k`-AP-free set contains `S n` for infinitely many `n`.

Proof. Take `u 0 = 0`, `u (i + 1) = 2 b (u i) + 1`, so that `2 b (u i) < b (u i')` for `i < i'` and the scale
ranges of the `S (u i)` are disjoint. Let `A` be the union of the `S (u i)`. If `x < y < z` are consecutive terms of
a progression and each lies in a window, the three windows are the same one (`three`): a gap between two windows
is longer than a window, so `z = 2 y - x` falls between windows otherwise. By induction all `k` terms of a
progression in `A` lie in one window `j₀`, a number lies in one window only (`scale_unique`), so every term comes
from an `S (u i)` whose scale range contains `j₀`, which is the same `i` for all terms: the progression lies in one
`S (u i)`, which is `k`-AP-free.
-/

namespace E142Glue

/- Copied from this lane's accepted file for the step
`Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R1.H2` (our own bridge lemma there). -/
/-- For `k ≥ 2`, a set of naturals is `k`-AP-free in the sense of the Erdős 142 file iff it
contains no `a, a + d, …, a + (k - 1) d` with `d > 0`. -/
lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have hAP : Set.IsAPOfLength
        (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
          Finset.card_range]
      · ext x
        simp [smul_eq_mul]
    have hsub : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hall i hi
    have h1 : (k : ℕ∞) ≤ 1 := h _ hsub hAP
    have h2 : k ≤ 1 := by exact_mod_cast h1
    omega
  · intro h t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        constructor
        · rintro ⟨n, -, rfl⟩
          simp
        · intro hx
          have hx' : x = a := hx
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [hx']⟩
      rw [ht1] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

/-- Scales grow by a factor 4. -/
lemma mono4 {u v : ℕ} (huv : u < v) : 4 * 4 ^ u ≤ 4 ^ v := by
  have h : 4 ^ (u + 1) ≤ 4 ^ v := Nat.pow_le_pow_right (by norm_num) huv
  rw [pow_succ] at h
  omega

/-- A number lies in at most one window `(4 · 4^j, 5 · 4^j]`. -/
lemma scale_unique {j j' x : ℕ} (h1 : 4 * 4 ^ j < x) (h2 : x ≤ 5 * 4 ^ j)
    (h3 : 4 * 4 ^ j' < x) (h4 : x ≤ 5 * 4 ^ j') : j = j' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := mono4 h
    omega
  · have := mono4 h
    omega

/-- Three consecutive terms of a progression, each in some window, lie in the same window. -/
lemma three {j j' j'' x y z : ℕ} (hxy : x < y) (hz : x + z = 2 * y)
    (hx1 : 4 * 4 ^ j < x) (hx2 : x ≤ 5 * 4 ^ j)
    (hy1 : 4 * 4 ^ j' < y) (hy2 : y ≤ 5 * 4 ^ j')
    (hz1 : 4 * 4 ^ j'' < z) (hz2 : z ≤ 5 * 4 ^ j'') : j' = j ∧ j'' = j := by
  have h1 : j ≤ j' := by
    by_contra h
    have := mono4 (not_le.1 h)
    omega
  have h2 : j' ≤ j'' := by
    by_contra h
    have := mono4 (not_le.1 h)
    omega
  have h3 : j' = j := by
    by_contra h
    have hlt : j < j' := by omega
    have e1 := mono4 hlt
    rcases Nat.eq_or_lt_of_le h2 with e | e
    · rw [← e] at hz1 hz2
      omega
    · have e2 := mono4 e
      omega
  refine ⟨h3, ?_⟩
  by_contra h
  have hlt : j' < j'' := by omega
  have := mono4 hlt
  omega

lemma three' {j x y z : ℕ} (hxy : x < y) (hz : x + z = 2 * y)
    (hx : 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j)
    (hy : ∃ j', 4 * 4 ^ j' < y ∧ y ≤ 5 * 4 ^ j')
    (hzw : ∃ j'', 4 * 4 ^ j'' < z ∧ z ≤ 5 * 4 ^ j'') :
    (4 * 4 ^ j < y ∧ y ≤ 5 * 4 ^ j) ∧ (4 * 4 ^ j < z ∧ z ≤ 5 * 4 ^ j) := by
  obtain ⟨j', hy1, hy2⟩ := hy
  obtain ⟨j'', hz1, hz2⟩ := hzw
  obtain ⟨e1, e2⟩ := three hxy hz hx.1 hx.2 hy1 hy2 hz1 hz2
  rw [e1] at hy1 hy2
  rw [e2] at hz1 hz2
  exact ⟨⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩

/-- Gluing: if `S n` lives in the windows of scales `j ∈ [b n, 2 b n)` and `n ≤ b n`, then along
`u 0 = 0`, `u (i + 1) = 2 b (u i) + 1` the scale ranges are disjoint, a progression of length `k ≥ 3` in the
union stays in one window, hence in one `S (u i)`. -/
theorem glue : ∀ k : ℕ, 3 ≤ k → ∀ (b : ℕ → ℕ) (S : ℕ → Finset ℕ), (∀ n, n ≤ b n) →
    (∀ n x, x ∈ S n → ∃ j ∈ Finset.Ico (b n) (2 * b n), 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j) →
    (∀ n, (S n : Set ℕ).IsAPOfLengthFree k) →
    ∃ A : Set ℕ, A.IsAPOfLengthFree k ∧ ∃ᶠ n in Filter.atTop, (S n : Set ℕ) ⊆ A := by
  intro k hk b S hb hS hfree
  obtain ⟨u, hu0, hus⟩ : ∃ u : ℕ → ℕ, u 0 = 0 ∧ ∀ i, u (i + 1) = 2 * b (u i) + 1 :=
    ⟨fun i => Nat.rec 0 (fun _ n => 2 * b n + 1) i, rfl, fun i => rfl⟩
  have hsep1 : ∀ i, 2 * b (u i) < b (u (i + 1)) := by
    intro i
    have h := hb (u (i + 1))
    have e := hus i
    omega
  have hsep : ∀ d i, 2 * b (u i) < b (u (i + d + 1)) := by
    intro d
    induction d with
    | zero =>
      intro i
      exact hsep1 i
    | succ d ih =>
      intro i
      have h1 := ih i
      have h2 := hsep1 (i + d + 1)
      have e : i + (d + 1) + 1 = (i + d + 1) + 1 := by ring
      rw [e]
      omega
  have hui : ∀ i, i ≤ u i := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h1 := hus i
      have h2 := hb (u i)
      omega
  refine ⟨{x | ∃ i, x ∈ S (u i)}, ?_, ?_⟩
  · rw [isAPOfLengthFree_iff (by omega)]
    intro a d hd hall
    have hterm : ∀ t, t < k → ∃ i j, a + t * d ∈ S (u i) ∧ b (u i) ≤ j ∧ j < 2 * b (u i) ∧
        4 * 4 ^ j < a + t * d ∧ a + t * d ≤ 5 * 4 ^ j := by
      intro t ht
      obtain ⟨i, hi⟩ := hall t ht
      obtain ⟨j, hj, h1, h2⟩ := hS (u i) _ hi
      rw [Finset.mem_Ico] at hj
      exact ⟨i, j, hi, hj.1, hj.2, h1, h2⟩
    have hW : ∀ t, t < k → ∃ j, 4 * 4 ^ j < a + t * d ∧ a + t * d ≤ 5 * 4 ^ j := by
      intro t ht
      obtain ⟨i, j, -, -, -, h1, h2⟩ := hterm t ht
      exact ⟨j, h1, h2⟩
    obtain ⟨i0, j0, hi0, hj1, hj2, hw1, hw2⟩ := hterm 0 (by omega)
    have hall0 : ∀ t, t < k → 4 * 4 ^ j0 < a + t * d ∧ a + t * d ≤ 5 * 4 ^ j0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        rcases Nat.lt_or_ge t 2 with h2 | h2
        · have h01 := three' (x := a + 0 * d) (y := a + 1 * d) (z := a + 2 * d) (by omega)
            (by ring) ⟨hw1, hw2⟩ (hW 1 (by omega)) (hW 2 (by omega))
          interval_cases t
          · exact ⟨hw1, hw2⟩
          · exact h01.1
        · obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
          have hprev := ih m (by omega) (by omega)
          have e1 : (m + 1) * d = m * d + d := by ring
          have h := three' (x := a + m * d) (y := a + (m + 1) * d) (z := a + (m + 2) * d)
            (by omega) (by ring) hprev (hW (m + 1) (by omega)) (hW (m + 2) ht)
          exact h.2
    have hin : ∀ t, t < k → a + t * d ∈ S (u i0) := by
      intro t ht
      obtain ⟨i, j, hi, hb1, hb2, h1, h2⟩ := hterm t ht
      obtain ⟨g1, g2⟩ := hall0 t ht
      have hj : j = j0 := scale_unique h1 h2 g1 g2
      rw [hj] at hb1 hb2
      rcases Nat.lt_trichotomy i i0 with h | h | h
      · have h3 := hsep (i0 - i - 1) i
        rw [show i + (i0 - i - 1) + 1 = i0 by omega] at h3
        omega
      · rw [← h]
        exact hi
      · have h3 := hsep (i - i0 - 1) i0
        rw [show i0 + (i - i0 - 1) + 1 = i by omega] at h3
        omega
    exact (isAPOfLengthFree_iff (by omega) _).1 (hfree (u i0)) a d hd
      (fun t ht => Finset.mem_coe.2 (hin t ht))
  · rw [Filter.frequently_atTop]
    intro n
    exact ⟨u n, hui n, fun x hx => ⟨n, Finset.mem_coe.1 hx⟩⟩

end E142Glue

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R3.H1 :=
  E142Glue.glue
