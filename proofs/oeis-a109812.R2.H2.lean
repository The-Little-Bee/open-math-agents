import OMAReductions.R_oeis_a109812_R2

-- Credit: @JohannesDav

namespace GreedyBits

open OMA.S_oeis_a109812

private def admissible (L : List ℕ) : Set ℕ :=
  {m | 1 ≤ m ∧ m ∉ L ∧ m &&& L.getLast! = 0}

private noncomputable def pick (L : List ℕ) := sInf (admissible L)

private theorem exists_admissible (L : List ℕ) : (admissible L).Nonempty := by
  let k := max L.sum L.getLast!
  have big := Nat.lt_two_pow_self (n := k)
  have hs : L.sum ≤ k := le_max_left _ _
  have hl : L.getLast! ≤ k := le_max_right _ _
  refine ⟨2 ^ k, by omega, ?_, ?_⟩
  · intro h
    have := List.le_sum_of_mem h
    omega
  · rw [Nat.two_pow_and, Nat.testBit_eq_false_of_lt (hl.trans_lt big)]
    simp

private theorem pick_spec (L : List ℕ) : pick L ∈ admissible L :=
  Nat.sInf_mem (exists_admissible L)

private theorem step (n : ℕ) : terms (n + 1) = terms n ++ [pick (terms n)] := rfl

@[simp] theorem length_terms (n : ℕ) : (terms n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [step, ih]

theorem terms_nodup (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [step, ← List.concat_eq_append]
    exact List.Nodup.concat (pick_spec _).2.1 ih

private theorem indexed_step (n : ℕ) : a (n + 2) = pick (terms n) := by
  simp only [a, Nat.add_succ_sub_one, step, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem indexed_last (n : ℕ) : (terms n).getLast! = a (n + 1) := by
  cases n with
  | zero => rfl
  | succ n => rw [indexed_step, step, List.getLast!_eq_getLast?_getD, List.getLast?_concat]; rfl

theorem submask_previously_seen (n m : ℕ) (hm : 0 < m)
    (hmask : m &&& a (n+2) = m) (hne : m ≠ a (n+2)) : m ∈ terms n := by
  rw [indexed_step] at hmask hne
  have hlt : m < pick (terms n) := lt_of_le_of_ne (hmask ▸ Nat.and_le_right) hne
  by_contra fresh
  have hd : m &&& (terms n).getLast! = 0 := by
    calc
      _ = (m &&& pick (terms n)) &&& (terms n).getLast! := by rw [hmask]
      _ = 0 := by rw [Nat.and_assoc, (pick_spec _).2.2]; simp
  exact (not_le_of_gt hlt) (Nat.sInf_le (s := admissible (terms n)) ⟨hm, fresh, hd⟩)


private theorem last_mem_terms (n : ℕ) : (terms n).getLast! ∈ terms n := by
  cases n with
  | zero => simp [terms]
  | succ n => simp [step]

theorem below_missing_power {k : ℕ} (hk : 0 < k) (n : ℕ)
    (missing : 2 ^ k ∉ terms n) : ∀ x ∈ terms n, x < 2 ^ k := by
  induction n with
  | zero =>
    intro x hx
    simp [terms] at hx
    subst x
    exact one_lt_pow₀ (by decide) (by omega)
  | succ n ih =>
    rw [step] at missing ⊢
    simp only [List.mem_append, List.mem_singleton, not_or] at missing
    have prev := ih missing.1
    have disj : 2 ^ k &&& (terms n).getLast! = 0 := by
      rw [Nat.two_pow_and, Nat.testBit_eq_false_of_lt (prev _ (last_mem_terms n))]
      simp
    have le : pick (terms n) ≤ 2 ^ k :=
      Nat.sInf_le (s := admissible (terms n)) ⟨Nat.one_le_two_pow, missing.1, disj⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact prev _ hx
    · simp only [List.mem_singleton] at hx
      omega

theorem power_seen (k : ℕ) (hk : 0 < k) : 2 ^ k ∈ terms (2 ^ k) := by
  by_contra missing
  have inc : (terms (2 ^ k)).toFinset ⊆ Finset.range (2 ^ k) := by
    intro x hx
    exact Finset.mem_range.mpr (below_missing_power hk _ missing x (List.mem_toFinset.mp hx))
  have h := Finset.card_le_card inc
  rw [List.toFinset_card_of_nodup (terms_nodup _), length_terms, Finset.card_range] at h
  omega


theorem terms_mono {m n x : ℕ} (hmn : m ≤ n) (hx : x ∈ terms m) : x ∈ terms n := by
  induction hmn with
  | refl => exact hx
  | step _ ih => rw [step]; exact List.mem_append_left _ ih

private theorem appeared {x : ℕ} (hx : x ≠ 1) (n : ℕ) (h : x ∈ terms n) :
    ∃ j, j < n ∧ pick (terms j) = x := by
  induction n with
  | zero => simp [terms, hx] at h
  | succ n ih =>
    rw [step] at h
    rcases List.mem_append.mp h with old | new
    · obtain ⟨j, hj, he⟩ := ih old
      exact ⟨j, by omega, he⟩
    · exact ⟨n, by omega, (List.mem_singleton.mp new).symm⟩

theorem initial_segment_seen (x : ℕ) :
    ∃ n, ∀ m, 1 ≤ m → m ≤ x → m ∈ terms n := by
  induction x with
  | zero => exact ⟨0, by omega⟩
  | succ x ih =>
    obtain ⟨N, hN⟩ := ih
    let k := max (terms N).sum (x + 1) + 1
    have hs : (terms N).sum < k := Nat.lt_succ_of_le (le_max_left _ _)
    have hx : x + 1 < k := Nat.lt_succ_of_le (le_max_right _ _)
    have big := Nat.lt_two_pow_self (n := k)
    obtain ⟨j, _, hj⟩ := appeared (x := 2 ^ k) (by omega) _ (power_seen k (by omega))
    have memj : 2 ^ k ∈ terms (j + 1) := by simp [step, hj]
    have later : N ≤ j := by
      by_contra! he
      have := List.le_sum_of_mem (terms_mono (by omega : j + 1 ≤ N) memj)
      omega
    refine ⟨j + 2, fun m hm hmx => ?_⟩
    by_cases small : m ≤ x
    · exact terms_mono (by omega) (hN m hm small)
    by_cases old : m ∈ terms (j + 1)
    · exact terms_mono (by omega) old
    have hl : (terms (j + 1)).getLast! = 2 ^ k := by simp [step, hj]
    have hd : m &&& (terms (j + 1)).getLast! = 0 := by
      rw [hl, Nat.and_two_pow, Nat.testBit_eq_false_of_lt (by omega)]
      simp
    have le : pick (terms (j + 1)) ≤ m :=
      Nat.sInf_le (s := admissible _) ⟨hm, old, hd⟩
    have sp := pick_spec (terms (j + 1))
    have eq : pick (terms (j + 1)) = m := by
      by_contra ne
      exact sp.2.1 (terms_mono (by omega) (hN _ sp.1 (by omega)))
    simp [step (j + 1), eq]

theorem visits_every_positive {x : ℕ} (hx : 1 ≤ x) : ∃ i, 1 ≤ i ∧ a i = x := by
  by_cases one : x = 1
  · exact ⟨1, by decide, one.symm⟩
  obtain ⟨n, hn⟩ := initial_segment_seen x
  obtain ⟨j, _, hj⟩ := appeared one n (hn x hx le_rfl)
  exact ⟨j + 2, by omega, (indexed_step j).trans hj⟩


theorem indexed_mem (n : ℕ) : a (n + 1) ∈ terms n := indexed_last n ▸ last_mem_terms n

theorem indexed_injective : Function.Injective (fun n : ℕ => a (n + 1)) := by
  suffices sep : ∀ i j : ℕ, i < j → a (i + 1) ≠ a (j + 1) by
    intro i j eq
    rcases lt_trichotomy i j with lt | same | gt
    · exact (sep _ _ lt eq).elim
    · exact same
    · exact (sep _ _ gt eq.symm).elim
  intro i j hij eq
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [indexed_step] at eq
  exact (pick_spec (terms n)).2.1 (eq ▸ terms_mono (by omega : i ≤ n) (indexed_mem i))

theorem earlier_of_submask {i j : ℕ} (hpos : 0 < a (i + 1))
    (mask : a (i + 1) &&& a (j + 1) = a (i + 1))
    (ne : a (i + 1) ≠ a (j + 1)) : i < j := by
  cases j with
  | zero =>
    have small : a (i + 1) ≤ 1 := mask ▸ Nat.and_le_right (m := a 1)
    have h1 : a 1 = 1 := rfl
    rw [h1] at ne
    omega
  | succ j =>
    have hm := submask_previously_seen j _ hpos mask ne
    by_cases one : a (i + 1) = 1
    · have t : i = 0 := indexed_injective (show a (i+1) = a (0+1) from one)
      omega
    obtain ⟨q, hq, he⟩ := appeared one j hm
    have t : q + 1 = i := indexed_injective ((indexed_step q).trans he)
    omega


theorem adjacent_disjoint (n : ℕ) : a (n+1) &&& a (n+2) = 0 := by
  rw [← indexed_last, indexed_step, Nat.and_comm]
  exact (pick_spec _).2.2

theorem term_positive (n : ℕ) : 0 < a (n+1) := by
  cases n with
  | zero => exact Nat.zero_lt_one
  | succ n => rw [indexed_step]; exact (pick_spec _).1

end GreedyBits

namespace GreedyBits

open Finset
open scoped BigOperators FinsetFamily

/-- The first ranks of a Boolean lattice cannot all be mostly covered by too few antichains. -/
theorem sparse_rank {k H : ℕ} (hk : 2 * H ≤ k)
    (F : Fin H → Finset (Finset (Fin k)))
    (hF : ∀ c, IsAntichain (· ⊆ ·) (F c : Set (Finset (Fin k)))) :
    ∃ r ∈ range (2 * H + 1),
      (∑ c, (((F c).slice r).card : ℚ) / k.choose r) < 1 / 2 := by
  classical
  by_contra! h
  have hcap (c : Fin H) :
      ∑ r ∈ range (2 * H + 1), (((F c).slice r).card : ℚ) / k.choose r ≤ 1 := by
    calc
      _ ≤ ∑ r ∈ range (k + 1), (((F c).slice r).card : ℚ) / k.choose r :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
      _ ≤ 1 := by
        simpa using (lubell_yamamoto_meshalkin_inequality_sum_card_div_choose
          (𝕜 := ℚ) (hF c))
  have lo := sum_le_sum (s := range (2 * H + 1)) h
  rw [sum_comm] at lo
  have hi := sum_le_sum (s := (univ : Finset (Fin H))) (fun c _ => hcap c)
  have both := lo.trans hi
  simp at both
  linarith


/-- At a fixed rank, every strict compression must use a distinct pair of a color
and a lower-rank set. -/
theorem bad_rank_bound {k H r : ℕ}
    (color : Finset (Fin k) → Fin H) (low : Finset (Fin k) → Finset (Fin k))
    (sub : ∀ s, low s ⊆ s) (inj : Function.Injective (fun s => (color s, low s))) :
    ((univ.powersetCard r).filter (fun s : Finset (Fin k) => low s ≠ s)).card ≤
      H * ((univ : Finset (Finset (Fin k))).filter (fun s => s.card < r)).card := by
  classical
  let B := (univ.powersetCard r).filter (fun s : Finset (Fin k) => low s ≠ s)
  let L := (univ : Finset (Finset (Fin k))).filter (fun s => s.card < r)
  have bd : B.card ≤ ((univ : Finset (Fin H)).product L).card := by
    apply card_le_card_of_injOn (fun s => (color s, low s))
    · intro s hs
      obtain ⟨hr, hn⟩ := mem_filter.mp hs
      have eqr := (mem_powersetCard.mp hr).2
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub s, hn⟩)
      simpa [L, eqr] using (show (low s).card < r by omega)
    · exact inj.injOn
  simpa [B, L] using bd


/-- Reversal of successor visit times makes each unchanged color class an antichain. -/
theorem good_antichain {k H : ℕ}
    (color : Finset (Fin k) → Fin H) (low : Finset (Fin k) → Finset (Fin k))
    (time : Finset (Fin k) → ℕ)
    (reverseTime : ∀ s t, s ⊂ t → time t < time s)
    (maskTime : ∀ s t, color s = color t → low s ⊂ low t → time s < time t)
    (c : Fin H) :
    IsAntichain (· ⊆ ·)
      ((univ.filter (fun s : Finset (Fin k) => color s = c ∧ low s = s) :
          Finset (Finset (Fin k))) : Set (Finset (Fin k))) := by
  intro s hs t ht hne hst
  obtain ⟨cs, bs⟩ := (mem_filter.mp hs).2
  obtain ⟨ct, bt⟩ := (mem_filter.mp ht).2
  have hproper := Finset.ssubset_iff_subset_ne.mpr ⟨hst, hne⟩
  have rev := reverseTime s t hproper
  have fwd := maskTime s t (cs.trans ct.symm) (by simpa only [bs, bt] using hproper)
  omega


private theorem lower_layers (k r : ℕ) :
    ((univ : Finset (Finset (Fin k))).filter (fun s => s.card < r)).card =
      ∑ j ∈ range r, k.choose j := by
  classical
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset (Finset (Fin k)))
    (range r) Finset.card
  simp only [mem_range] at h
  rw [← h]
  apply sum_congr rfl
  intro j _
  have he : (univ.filter (fun s : Finset (Fin k) => s.card = j)) = univ.powersetCard j := by
    ext s
    simp
  simp [he, card_powersetCard]

private theorem lower_layers_small {k H r : ℕ} (hk : (2 * H + 2)^2 ≤ k) (hr : r ≤ 2*H) :
    2 * H * (∑ j ∈ range r, k.choose j) ≤ k.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have prev := ih (by omega)
    have scale : (2 * H + 1) * (r + 1) ≤ k - r := by
      have le := Nat.mul_le_mul_left (2 * H + 1) hr
      have rk : r ≤ k := by nlinarith
      have sub := Nat.sub_add_cancel rk
      nlinarith
    have ratio : (2 * H + 1) * k.choose r ≤ k.choose (r + 1) := by
      apply Nat.le_of_mul_le_mul_right (c := r + 1) _ (by omega)
      rw [Nat.choose_succ_right_eq]
      calc
        _ = k.choose r * ((2 * H + 1) * (r + 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ scale
    rw [sum_range_succ, Nat.mul_add]
    rw [Nat.add_mul, one_mul] at ratio
    omega

/-- An injective encoding by a color and a subset cannot reverse strict inclusion
in visit order while preserving it within each color's low masks. -/
theorem boolean_obstruction {k H : ℕ} (hk : (2 * H + 2)^2 ≤ k)
    (color : Finset (Fin k) → Fin H) (low : Finset (Fin k) → Finset (Fin k))
    (time : Finset (Fin k) → ℕ) (sub : ∀ s, low s ⊆ s)
    (inj : Function.Injective (fun s => (color s, low s)))
    (rev : ∀ s t, s ⊂ t → time t < time s)
    (fwd : ∀ s t, color s = color t → low s ⊂ low t → time s < time t) : False := by
  classical
  let F (c : Fin H) := univ.filter (fun s : Finset (Fin k) => color s = c ∧ low s = s)
  obtain ⟨r, hr, sparse⟩ := sparse_rank (by nlinarith : 2 * H ≤ k) F
    (good_antichain color low time rev fwd)
  have hr' : r ≤ 2 * H := by simpa [Nat.lt_succ_iff] using hr
  let layer := (univ : Finset (Fin k)).powersetCard r
  let good := layer.filter (fun s => low s = s)
  have fibers (c : Fin H) : (F c).slice r = good.filter (fun s => color s = c) := by
    ext s
    simp [F, good, layer, slice, and_comm, and_assoc]
  have count : (∑ c, ((F c).slice r).card) = good.card := by
    simp_rw [fibers]
    simpa using sum_card_fiberwise_eq_card_filter good univ color
  have partition := card_filter_add_card_filter_not (s := layer) (fun s => low s = s)
  have allcard : layer.card = k.choose r := by simp [layer, card_powersetCard]
  change good.card + _ = _ at partition
  rw [allcard] at partition
  have bad := bad_rank_bound (r := r) color low sub inj
  rw [lower_layers] at bad
  have small := lower_layers_small hk hr'
  have twice : k.choose r ≤ 2 * good.card := by
    change (layer.filter _).card ≤ _ at bad
    have beq : layer.filter (fun s => ¬low s = s) = layer.filter (fun s => low s ≠ s) := by ext; simp
    rw [beq] at partition
    rw [mul_assoc] at small
    omega
  have denom : 0 < (k.choose r : ℚ) := by exact_mod_cast Nat.choose_pos (by nlinarith : r ≤ k)
  rw [← sum_div, ← Nat.cast_sum, count, div_lt_iff₀ denom] at sparse
  have twiceQ : (k.choose r : ℚ) ≤ 2 * good.card := by exact_mod_cast twice
  linarith


end GreedyBits

namespace GreedyBits

open Finset

def lowBits (k w : ℕ) : Finset (Fin k) := univ.filter (fun i => w.testBit i)

def guarded {k : ℕ} (s : Finset (Fin k)) : ℕ :=
  Finset.equivBitIndices.symm ((range (k+1)) \ s.image Fin.val)

private theorem guarded_bit {k : ℕ} (s : Finset (Fin k)) (i : ℕ) :
    (guarded s).testBit i = true ↔ i < k+1 ∧ i ∉ s.image Fin.val := by
  have eq := Finset.equivBitIndices.apply_symm_apply ((range (k+1)) \ s.image Fin.val)
  change (guarded s).bitIndices.toFinset = _ at eq
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, eq]
  simp

theorem guarded_low {k : ℕ} (s : Finset (Fin k)) (i : Fin k) :
    (guarded s).testBit i = true ↔ i ∉ s := by
  rw [guarded_bit]
  simp [Nat.lt_succ_of_lt i.isLt, Fin.val_inj]

theorem guarded_large {k : ℕ} (s : Finset (Fin k)) : 2^k ≤ guarded s := by
  apply Nat.two_pow_le_of_mem_bitIndices
  rw [Nat.mem_bitIndices, guarded_bit]
  simp only [Nat.lt_succ_self, true_and, mem_image, not_exists, not_and]
  intro i _ he
  exact i.isLt.ne he

theorem guarded_empty (k : ℕ) : guarded (∅ : Finset (Fin k)) = 2^(k+1)-1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [guarded_bit]

theorem guarded_injective {k : ℕ} : Function.Injective (@guarded k) := by
  intro s t h
  ext i
  have := (guarded_low s i).symm.trans (h ▸ guarded_low t i)
  tauto

private theorem mask_of_bits {x y : ℕ}
    (h : ∀ i, x.testBit i = true → y.testBit i = true) : x &&& y = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  cases e : x.testBit i <;> simp [*, h i]

theorem guarded_reverse {k : ℕ} {s t : Finset (Fin k)} (h : s ⊆ t) :
    guarded t &&& guarded s = guarded t := by
  apply mask_of_bits
  intro i hi
  rw [guarded_bit] at hi ⊢
  exact ⟨hi.1, fun hm => hi.2 (image_subset_image h hm)⟩

theorem low_subset_of_disjoint {k w : ℕ} (s : Finset (Fin k)) (hd : w &&& guarded s = 0) :
    lowBits k w ⊆ s := by
  intro i hi
  by_contra hs
  have h := congrArg (fun x : ℕ => x.testBit i) hd
  have hw := (mem_filter.mp hi).2
  simp [hw, (guarded_low s i).2 hs] at h

theorem mask_of_high_low {k x y : ℕ} (high : x / 2^k = y / 2^k)
    (low : lowBits k x ⊆ lowBits k y) : x &&& y = x := by
  apply mask_of_bits
  intro i hi
  by_cases h : i < k
  · have hm : (⟨i,h⟩ : Fin k) ∈ lowBits k x := by simpa [lowBits] using hi
    exact (mem_filter.mp (low hm)).2
  · have he := congrArg (fun v : ℕ => v.testBit (i-k)) high
    simp only [Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega : k ≤ i)] at he
    rwa [← he]

theorem high_low_injective (k : ℕ) :
    Function.Injective (fun x => (x / 2^k, lowBits k x)) := by
  intro x y he
  have hi := congrArg Prod.fst he
  have lo := congrArg Prod.snd he
  change lowBits k x = lowBits k y at lo
  have xy := mask_of_high_low hi lo.le
  have yx := mask_of_high_low hi.symm lo.ge
  rw [Nat.and_comm, yx] at xy
  exact xy.symm

end GreedyBits

namespace GreedyBits

open OMA.S_oeis_a109812

theorem all_ones_excursion (H k : ℕ) (hk : (2 * H + 2)^2 ≤ k) :
    ∃ i T : ℕ, 1 ≤ i ∧ i < T ∧ H * 2^k ≤ a i ∧ a T = 2^(k+1)-1 := by
  classical
  have hk' : 0 < k := lt_of_lt_of_le (by positivity) hk
  have later (s : Finset (Fin k)) : ∃ j : ℕ, a (j+2) = guarded s := by
    have big := guarded_large s
    have pow := Nat.one_lt_two_pow hk'.ne'
    obtain ⟨i, hi, eq⟩ := visits_every_positive (x := guarded s) (by omega)
    have h1 : a 1 = 1 := rfl
    have ni : i ≠ 1 := by intro h; rw [h, h1] at eq; omega
    exact ⟨i-2, by rwa [Nat.sub_add_cancel (by omega : 2 ≤ i)]⟩
  choose j hj using later
  let w (s : Finset (Fin k)) := a (j s + 1)
  have jr (s t : Finset (Fin k)) (h : s ⊂ t) : j t < j s := by
    have strict := Finset.ssubset_iff_subset_ne.mp h
    have ne : guarded t ≠ guarded s := fun eq => strict.2 (guarded_injective eq.symm)
    have earlier := earlier_of_submask (i := j t + 1) (j := j s + 1)
      (term_positive _) (by simpa only [hj] using guarded_reverse strict.1)
      (by simpa only [hj] using ne)
    omega
  have winj : Function.Injective w := by
    intro s t eq
    have je : j s = j t := indexed_injective eq
    apply guarded_injective
    rw [← hj, ← hj, je]
  have large : ∃ s, H * 2^k ≤ w s := by
    by_contra! small
    let color (s : Finset (Fin k)) : Fin H :=
      ⟨w s / 2^k, (Nat.div_lt_iff_lt_mul (by positivity)).mpr (small s)⟩
    let low (s : Finset (Fin k)) := lowBits k (w s)
    apply boolean_obstruction hk color low j
    · intro s
      apply low_subset_of_disjoint
      rw [← hj]
      exact adjacent_disjoint _
    · intro s t eq
      apply winj
      apply high_low_injective k
      apply Prod.ext
      · exact congrArg (fun p : Fin H × Finset (Fin k) => p.1.val) eq
      · exact congrArg (fun p : Fin H × Finset (Fin k) => p.2) eq
    · exact jr
    · intro s t he hs
      have hl := Finset.ssubset_iff_subset_ne.mp hs
      apply earlier_of_submask (term_positive _)
      · exact mask_of_high_low (congrArg Fin.val he) hl.1
      · intro eq
        exact hl.2 (congrArg (lowBits k) eq)
  obtain ⟨s, hs⟩ := large
  have bound : j s ≤ j ∅ := by
    by_cases he : s = ∅
    · rw [he]
    · exact (jr _ _ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset _, Ne.symm he⟩)).le
  exact ⟨j s + 1, j ∅ + 2, by omega, by omega, hs, (hj ∅).trans (guarded_empty k)⟩

end GreedyBits

theorem OMA.solution : OMA.R_oeis_a109812_R2.H2 := by
  intro H
  exact ⟨_, GreedyBits.all_ones_excursion H _ le_rfl⟩
