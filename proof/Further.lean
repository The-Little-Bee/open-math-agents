import Complete
import KnownData

/-! Reuse the H2 primes on the already tabulated initial interval of H3. -/
namespace Further
open CertifiedBands PrimeStep
set_option exponentiation.threshold 32768
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem gapBounds : ∀ n ∈ gaps, 51359 ≤ n ∧ n ≤ 66328 := by decide +kernel
theorem gapCount : gaps.length = 53 ∧ gaps.Nodup := by decide +kernel

theorem prime : ∀ e ∈ exps, (2^e + 3 : ℕ).Prime := by
  intro e he
  simp only [exps, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact prime_20724_from_1
  · exact prime_4552_from_1
  · exact prime_4060_from_1
  · exact prime_4002_from_1
  · exact prime_4062_from_1

theorem covered (n : ℕ) (lo : 50000 < n) (hi : n ≤ 66328) (hg : n ∉ gaps) :
    splitAt n := by
  have h := TotientBands.block_ok verify 14 50001 verified_14_0 n (by omega) (by omega)
  rw [verify, if_pos hi] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_map] at h
  obtain ⟨⟨hpos, hlt, hk, hm⟩, e, he, heq⟩ := h.resolve_right hg
  refine ⟨part n, n - part n, e, hpos, by omega, by omega, ?_, prime e he⟩
  rw [TailData.totients _ hk, TailData.totients _ hm]
  exact heq.symm

theorem initial (n : ℕ) (lo : 15000 < n) (hi : n ≤ 51358) : splitAt n := by
  by_cases h : n ≤ 50000
  · exact verifiedRange n lo h
  · apply covered n (by omega) (by omega)
    intro hg
    have := (gapBounds n hg).1
    omega

theorem rest_iff : TailData.H3 ↔ (∀ n ∈ gaps, splitAt n) ∧ TailData.rest := by
  constructor
  · intro h
    constructor
    · intro n hn
      have := (gapBounds n hn).1
      exact h n (by omega)
    · exact fun n hn => h n (by omega)
  · rintro ⟨g,r⟩ n hn
    by_cases hi : n ≤ 66328
    · by_cases hg : n ∈ gaps
      · exact g n hg
      · exact covered n hn hi hg
    · exact r n (by omega)

theorem withTwo (p : (2^17220+3 : ℕ).Prime) (q : (2^8739+3 : ℕ).Prime) :
    TailData.H3 ↔ TailData.rest := by
  apply TailData.remaining
  intro e he
  simp only [TailData.exps,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p
  · exact prime_20724_from_1
  · exact prime_4552_from_1
  · exact prime_4060_from_1
  · exact prime_4062_from_1
  · exact prime_4002_from_1
  · exact q
end Further

#print axioms Further.gapBounds
#print axioms Further.gapCount
#print axioms Further.covered
#print axioms Further.initial
#print axioms Further.rest_iff
#print axioms Further.withTwo
