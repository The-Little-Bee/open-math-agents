import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R1
import Mathlib

namespace A9E396E

open Finset
open scoped BigOperators

theorem h1 : ∀ (A S : Finset ℕ) (M T w : ℕ), 0 < M → 0 ∈ A → M * T ∈ A →
    (∀ t ∈ S, 0 < t ∧ t ≤ T ∧
      ∀ a ∈ A, a < M * t → a + w < M * t) →
    S.card ≤ ∑ ab ∈ (A ×ˢ A).filter (fun ab =>
      ab.1 < ab.2 ∧ ∀ c ∈ A, ab.1 < c → ab.2 ≤ c),
      (ab.2 / M - (ab.1 + w) / M) := by
  intro A S M T w hM h0 hT hS
  have hsub : S ⊆ ((A ×ˢ A).filter (fun ab =>
      ab.1 < ab.2 ∧ ∀ c ∈ A, ab.1 < c → ab.2 ≤ c)).biUnion
        (fun ab => Finset.Ioc ((ab.1 + w) / M) (ab.2 / M)) := by
    intro t ht
    obtain ⟨htpos, htT, hgap⟩ := hS t ht
    have hMt : 0 < M * t := Nat.mul_pos hM htpos
    have hlo : (A.filter (fun c => c < M * t)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨h0, hMt⟩⟩
    have hhi : (A.filter (fun c => M * t ≤ c)).Nonempty :=
      ⟨M * T, Finset.mem_filter.mpr ⟨hT, Nat.mul_le_mul_left _ htT⟩⟩
    have ha := Finset.mem_filter.mp (Finset.max'_mem _ hlo)
    have hb := Finset.mem_filter.mp (Finset.min'_mem _ hhi)
    set a := (A.filter (fun c => c < M * t)).max' hlo with ha_def
    set b := (A.filter (fun c => M * t ≤ c)).min' hhi with hb_def
    refine Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha.1, hb.1⟩, by simp only; omega, ?_⟩, ?_⟩
    · intro c hc hac
      by_contra hcb
      push Not at hcb
      by_cases hct : c < M * t
      · have h1 : c ≤ a := Finset.le_max' (A.filter (fun c => c < M * t)) c
          (Finset.mem_filter.mpr ⟨hc, hct⟩)
        simp only at hac
        omega
      · have h2 : b ≤ c := Finset.min'_le (A.filter (fun c => M * t ≤ c)) c
          (Finset.mem_filter.mpr ⟨hc, by omega⟩)
        simp only at hcb
        omega
    · rw [Finset.mem_Ioc]
      have hg := hgap a ha.1 ha.2
      constructor
      · exact (Nat.div_lt_iff_lt_mul hM).mpr (by rw [mul_comm]; exact hg)
      · exact (Nat.le_div_iff_mul_le hM).mpr (by rw [mul_comm]; exact hb.2)
  calc S.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ = _ := by simp only [Nat.card_Ioc]

end A9E396E

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R1.H1 := A9E396E.h1
