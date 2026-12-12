import OMAReductions.R_oeis_a306833_R2

namespace OMA.R_oeis_a306833_R2_Proof

private def modPow2Aux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, acc, _, _ => acc
  | fuel + 1, base, acc, e, m =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * base) % m else acc
      modPow2Aux fuel ((base * base) % m) acc' (e / 2) m

private def modPow2 (e m : ℕ) : ℕ :=
  modPow2Aux 18 2 (1 % m) e m

private lemma modPow2Aux_modEq : ∀ fuel base acc e m, e < 2 ^ fuel →
    modPow2Aux fuel base acc e m ≡ acc * base ^ e [MOD m]
  | 0, _, acc, e, _, he => by
    have h0 : e = 0 := by omega
    subst h0
    simp [modPow2Aux]
    rfl
  | fuel + 1, base, acc, e, m, he => by
    simp only [modPow2Aux]
    by_cases h0 : e == 0
    · simp only [h0, ↓reduceIte]
      have he0 : e = 0 := by simpa using h0
      subst he0
      simp
      rfl
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih := modPow2Aux_modEq fuel ((base * base) % m)
        (if e % 2 == 1 then (acc * base) % m else acc) (e / 2) m hdiv
      have hsq : ((base * base) % m) ^ (e / 2) ≡ base ^ (2 * (e / 2)) [MOD m] := by
        have h1 : (base * base) % m ≡ base * base [MOD m] := Nat.mod_modEq (base * base) m
        have h2 := h1.pow (e / 2)
        have h3 : (base * base) ^ (e / 2) = base ^ (2 * (e / 2)) := by
          rw [← sq, ← pow_mul]
        simpa [h3] using h2
      by_cases hpar : e % 2 == 1
      · simp only [hpar, ↓reduceIte] at ih ⊢
        have he1 : e % 2 = 1 := by simpa using hpar
        have hacc : (acc * base) % m ≡ acc * base [MOD m] := Nat.mod_modEq (acc * base) m
        have hmul := ih.trans (hacc.mul hsq)
        have hexp : acc * base * base ^ (2 * (e / 2)) = acc * base ^ e := by
          have : e = 2 * (e / 2) + 1 := by omega
          conv_rhs => rw [this, pow_succ]
          ring
        simpa [hexp] using hmul
      · simp only [hpar, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        have he0 : e % 2 = 0 := by
          have : e % 2 ≠ 1 := by simpa using hpar
          omega
        have hmul := ih.trans (Nat.ModEq.mul_left acc hsq)
        have hexp : acc * base ^ (2 * (e / 2)) = acc * base ^ e := by
          have : e = 2 * (e / 2) := by omega
          conv_rhs => rw [this]
        simpa [hexp] using hmul

private lemma modPow2Aux_lt : ∀ fuel base acc e m, acc < m →
    modPow2Aux fuel base acc e m < m
  | 0, _, _, _, _, h => h
  | fuel + 1, base, acc, e, m, h => by
    simp only [modPow2Aux]
    split_ifs with h0 hpar
    · exact h
    · exact modPow2Aux_lt fuel _ _ _ _ (Nat.mod_lt _ (by omega))
    · exact modPow2Aux_lt fuel _ _ _ _ h

private lemma modPow2_eq {e m : ℕ} (hm : 1 < m) (he : e < 262144) :
    modPow2 e m = 2 ^ e % m := by
  have hmod : modPow2 e m ≡ 2 ^ e [MOD m] := by
    have h1 := modPow2Aux_modEq 18 2 (1 % m) e m (by omega)
    have h2 : 1 % m = 1 := Nat.mod_eq_of_lt hm
    simpa [modPow2, h2] using h1
  have hlt : modPow2 e m < m := modPow2Aux_lt 18 2 (1 % m) e m (Nat.mod_lt _ (by omega))
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hmod
  exact hmod

private def noDiv : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, d, p =>
    if p < d * d then true
    else if p % d == 0 then false
    else noDiv fuel (d + 2) p

private def isPrimeB (p : ℕ) : Bool :=
  if p == 2 then true
  else if p < 3 || p % 2 == 0 then false
  else noDiv 26 3 p

private lemma noDiv_spec : ∀ fuel d p,
    noDiv fuel d p = true →
    Odd d →
    ¬ 2 ∣ p →
    (∀ k, 2 ≤ k → k < d → ¬ k ∣ p) →
    ∀ k, 2 ≤ k → k * k ≤ p → ¬ k ∣ p
  | 0, _, _, h, _, _, _ => by simp [noDiv] at h
  | fuel + 1, d, p, h, hd, h2, hlt => by
    simp only [noDiv] at h
    split_ifs at h with hsq hdvd
    · intro k hk2 hksq
      apply hlt k hk2
      nlinarith
    · apply noDiv_spec fuel (d + 2) p h
      · rcases hd with ⟨t, rfl⟩
        exact ⟨t + 1, by ring⟩
      · exact h2
      · intro k hk2 hkd
        by_cases h1 : k < d
        · exact hlt k hk2 h1
        · by_cases h2' : k = d
          · subst h2'
            intro hdiv
            have : p % k = 0 := Nat.mod_eq_zero_of_dvd hdiv
            simp [this] at hdvd
          · have hk : k = d + 1 := by omega
            subst hk
            intro hdiv
            apply h2
            rcases hd with ⟨t, rfl⟩
            exact dvd_trans ⟨t + 1, by ring⟩ hdiv

private lemma isPrimeB_spec {p : ℕ} (h : isPrimeB p = true) : Nat.Prime p := by
  unfold isPrimeB at h
  split_ifs at h with h2 hsmall
  · have : p = 2 := by simpa using h2
    subst this; exact Nat.prime_two
  · have hp3 : 3 ≤ p := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hsmall
      omega
    have hpodd : p % 2 ≠ 0 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hsmall
      exact hsmall.2
    have hnot2 : ¬ 2 ∣ p := fun hd => hpodd (Nat.mod_eq_zero_of_dvd hd)
    have hnodiv := noDiv_spec 26 3 p h ⟨1, by ring⟩ hnot2 (by
      intro k hk2 hk3
      have : k = 2 := by omega
      subst this; exact hnot2)
    by_contra hnp
    have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hge2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
    exact hnodiv p.minFac hge2 (by simpa [sq] using hsq) (Nat.minFac_dvd p)

private def prodList : List ℕ → ℕ
  | [] => 1
  | p :: ps => p * prodList ps

private def checkPrimeList (d m : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => isPrimeB p && (modPow2 (d / p) m != 1) && checkPrimeList d m ps

private def checkNode (m d : ℕ) (ps : List ℕ) : Bool :=
  (3 ≤ m) && (m % 2 == 1) &&
  (0 < d) && (d < 262144) &&
  (prodList ps == d) &&
  (modPow2 d m == 1) &&
  checkPrimeList d m ps

private lemma prime_mem_of_dvd_prodList {p : ℕ} (hp : Nat.Prime p) :
    ∀ {ps : List ℕ}, (∀ q ∈ ps, Nat.Prime q) → p ∣ prodList ps → p ∈ ps
  | [], _, hdvd => by
    simp [prodList] at hdvd
    exact absurd hdvd hp.ne_one
  | q :: qs, hall, hdvd => by
    simp only [prodList] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have hq : Nat.Prime q := hall q (List.mem_cons_self ..)
      have heq : p = q := (hq.eq_one_or_self_of_dvd p h1).resolve_left hp.ne_one
      subst heq
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem q
        (prime_mem_of_dvd_prodList hp (fun r hr => hall r (List.mem_cons_of_mem q hr)) h2)

private lemma checkPrimeList_spec {d m : ℕ} :
    ∀ {ps : List ℕ}, checkPrimeList d m ps = true →
    ∀ p ∈ ps, Nat.Prime p ∧ modPow2 (d / p) m ≠ 1
  | [], _, _, hp => by cases hp
  | q :: qs, h, p, hp => by
    simp only [checkPrimeList, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨isPrimeB_spec h.1.1, h.1.2⟩
    · exact checkPrimeList_spec h.2 p hmem

private lemma next_eq_of_checkNode {m d : ℕ} {ps : List ℕ}
    (h : checkNode m d ps = true) :
    OMA.S_oeis_a306833.next m = ((m - 1) / d + 1) * d + 1 := by
  simp only [checkNode, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hm3, hmodd⟩, hd0⟩, hdlt⟩, hprod⟩, hpowd⟩, hplist⟩
  have hm1 : 1 < m := by omega
  have hodd : Odd m := ⟨m / 2, by omega⟩
  have h2d : 2 ^ d ≡ 1 [MOD m] := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hm1, ← modPow2_eq hm1 hdlt]
    exact hpowd
  have hord : orderOf (2 : ZMod m) = d := by
    apply orderOf_eq_of_pow_and_pow_div_prime hd0
    · have := (ZMod.natCast_eq_natCast_iff (2 ^ d) 1 m).mpr h2d
      simpa using this
    · intro p hp hpdvd
      have hmem : p ∈ ps :=
        prime_mem_of_dvd_prodList hp
          (fun q hq => (checkPrimeList_spec hplist q hq).1)
          (hprod.symm ▸ hpdvd)
      have hne := (checkPrimeList_spec hplist p hmem).2
      intro heq
      have hmod : 2 ^ (d / p) ≡ 1 [MOD m] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simpa using heq
      rw [Nat.ModEq, Nat.mod_eq_of_lt hm1] at hmod
      have hdivlt : d / p < 262144 := lt_of_le_of_lt (Nat.div_le_self d p) hdlt
      rw [← modPow2_eq hm1 hdivlt] at hmod
      exact hne hmod
  unfold OMA.S_oeis_a306833.next
  rw [dif_pos hodd, Nat.find_eq_iff]
  set q := (m - 1) / d + 1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hdm : (m - 1) % d < d := Nat.mod_lt _ hd0
    have hdiv := Nat.div_add_mod (m - 1) d
    have : q * d = d * ((m - 1) / d) + d := by ring
    omega
  · simp only [Nat.add_sub_cancel]
    rw [mul_comm, pow_mul]
    simpa using h2d.pow q
  · intro j hj ⟨hmj, h2j⟩
    have hjz : (2 : ZMod m) ^ (j - 1) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff (2 ^ (j - 1)) 1 m).mpr h2j
      simpa using this
    have hdvd : d ∣ (j - 1) := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hjz
    rcases hdvd with ⟨r, hr⟩
    have hdiv := Nat.div_add_mod (m - 1) d
    have hlo : (q - 1) * d < d * r := by
      have : (q - 1) * d = d * ((m - 1) / d) := by
        simp [q, mul_comm]
      omega
    have hhi : d * r < q * d := by omega
    have hr1 : q - 1 < r := by nlinarith
    have hr2 : r < q := by nlinarith
    omega

private inductive CertForest : Type
  | nil : CertForest
  | node (m d : ℕ) (ps : List ℕ) (children : CertForest) (sib : CertForest) : CertForest

private def checkForest (target : ℕ) : CertForest → Bool
  | .nil => true
  | .node m d ps children sib =>
    let nxt := ((m - 1) / d + 1) * d + 1
    checkNode m d ps &&
    (if target == 0 then nxt % 2 == 0 else nxt == target) &&
    checkForest m children &&
    checkForest target sib

private def collectSmall : CertForest → List ℕ → List ℕ
  | .nil, acc => acc
  | .node m _ _ children sib, acc =>
    let acc1 := if m ≤ 2000 then m :: acc else acc
    collectSmall sib (collectSmall children acc1)

private lemma checkForest_spec : ∀ f target acc,
    checkForest target f = true →
    (target = 0 ∨ ∃ n, Even (OMA.S_oeis_a306833.next^[n] target)) →
    (∀ x ∈ acc, ∃ n, Even (OMA.S_oeis_a306833.next^[n] x)) →
    ∀ x ∈ collectSmall f acc, ∃ n, Even (OMA.S_oeis_a306833.next^[n] x)
  | .nil, _, _, _, _, hacc => hacc
  | .node m d ps children sib, target, acc, hf, htgt, hacc => by
    simp only [checkForest, Bool.and_eq_true] at hf
    rcases hf with ⟨⟨⟨hnode, hlink⟩, hch⟩, hsib⟩
    have hnext : OMA.S_oeis_a306833.next m = ((m - 1) / d + 1) * d + 1 :=
      next_eq_of_checkNode hnode
    have hm_term : ∃ n, Even (OMA.S_oeis_a306833.next^[n] m) := by
      by_cases h0 : target = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hlink
        refine ⟨1, ?_⟩
        simp only [Function.iterate_one, hnext]
        exact Nat.even_iff.mpr hlink
      · have h0b : (target == 0) = false := beq_false_of_ne h0
        simp only [h0b, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hlink
        rcases htgt.resolve_left h0 with ⟨n, hn⟩
        refine ⟨n + 1, ?_⟩
        rw [Function.iterate_succ_apply, hnext, hlink]
        exact hn
    have hacc1 : ∀ x ∈ (if m ≤ 2000 then m :: acc else acc),
        ∃ n, Even (OMA.S_oeis_a306833.next^[n] x) := by
      intro x hx
      split_ifs at hx
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hm_term
        · exact hacc x hx'
      · exact hacc x hx
    have hacc2 := checkForest_spec children m _ hch (Or.inr hm_term) hacc1
    exact checkForest_spec sib target _ hsib htgt hacc2

private def mergeAux : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeAux fuel xs (y :: ys)
    else y :: mergeAux fuel (x :: xs) ys

private lemma mem_mergeAux : ∀ fuel xs ys x,
    x ∈ mergeAux fuel xs ys → x ∈ xs ∨ x ∈ ys
  | 0, xs, ys, x, h => by simpa [mergeAux] using h
  | _ + 1, [], ys, x, h => Or.inr h
  | _ + 1, a :: as, [], x, h => Or.inl h
  | fuel + 1, a :: as, b :: bs, x, h => by
    simp only [mergeAux] at h
    split_ifs at h with hle
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inl (List.mem_cons_self ..)
      · rcases mem_mergeAux fuel as (b :: bs) x h' with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem a h1)
        · exact Or.inr h2
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inr (List.mem_cons_self ..)
      · rcases mem_mergeAux fuel (a :: as) bs x h' with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem b h2)

private def mergePairs : List (List ℕ) → List (List ℕ)
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeAux 1050 x y :: mergePairs rest

private lemma mem_mergePairs : ∀ xss x l, l ∈ mergePairs xss → x ∈ l →
    ∃ l' ∈ xss, x ∈ l'
  | [], _, _, h, _ => by cases h
  | [a], _, l, h, hx => by
    simp only [mergePairs, List.mem_singleton] at h
    subst h
    exact ⟨l, List.mem_singleton_self l, hx⟩
  | a :: b :: rest, x, l, h, hx => by
    simp only [mergePairs, List.mem_cons] at h
    rcases h with rfl | hrest
    · rcases mem_mergeAux 1050 a b x hx with ha | hb
      · exact ⟨a, List.mem_cons_self .., ha⟩
      · exact ⟨b, List.mem_cons_of_mem a (List.mem_cons_self ..), hb⟩
    · rcases mem_mergePairs rest x l hrest hx with ⟨l', hl', hxl'⟩
      exact ⟨l', List.mem_cons_of_mem a (List.mem_cons_of_mem b hl'), hxl'⟩

private def mergeAll : ℕ → List (List ℕ) → List ℕ
  | 0, _ => []
  | _ + 1, [] => []
  | _ + 1, [x] => x
  | fuel + 1, xss => mergeAll fuel (mergePairs xss)

private lemma mem_mergeAll : ∀ fuel xss x, x ∈ mergeAll fuel xss → ∃ l ∈ xss, x ∈ l
  | 0, _, _, h => by cases h
  | _ + 1, [], _, h => by cases h
  | _ + 1, [a], x, h => ⟨a, List.mem_singleton_self a, h⟩
  | fuel + 1, a :: b :: rest, x, h => by
    simp only [mergeAll] at h
    rcases mem_mergeAll fuel (mergePairs (a :: b :: rest)) x h with ⟨l, hl, hxl⟩
    exact mem_mergePairs (a :: b :: rest) x l hl hxl

private def sortSmall (xs : List ℕ) : List ℕ :=
  mergeAll 12 (xs.map fun x => [x])

private lemma mem_sortSmall {xs : List ℕ} {x : ℕ} (h : x ∈ sortSmall xs) : x ∈ xs := by
  rcases mem_mergeAll 12 (xs.map fun y => [y]) x h with ⟨l, hl, hxl⟩
  rcases List.mem_map.mp hl with ⟨y, hy, rfl⟩
  have : x = y := List.mem_singleton.mp hxl
  subst this
  exact hy

private def checkOdds : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | n + 1, k, x :: xs => (x == k) && checkOdds n (k + 2) xs
  | _ + 1, _, [] => false

private lemma checkOdds_spec : ∀ n k xs, checkOdds n k xs = true →
    ∀ i < n, k + 2 * i ∈ xs
  | 0, _, _, _, _, hi => by omega
  | n + 1, k, [], h, _, _ => by simp [checkOdds] at h
  | n + 1, k, x :: xs, h, i, hi => by
    simp only [checkOdds, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hrest⟩
    cases i with
    | zero => simp
    | succ j =>
      have hj := checkOdds_spec n (x + 2) xs hrest j (by omega)
      have heq : x + 2 * (j + 1) = x + 2 + 2 * j := by ring
      rw [heq]
      exact List.mem_cons_of_mem x hj

private def forest0 : CertForest :=
  (.node 4177 87 [3,29] (.node 3961 232 [2,2,2,29] (.node 3305 660 [2,2,3,5,11] (.node 3277 28 [2,2,7] (.node 3121 156 [2,2,3,13] (.node 2081 1040 [2,2,2,2,5,13] (.node 1965 260 [2,2,5,13] .nil .nil) (.node 2341 780 [2,2,3,5,13] (.node 1171 1170 [2,3,3,5,13] (.node 869 390 [2,3,5,13] .nil (.node 917 390 [2,3,5,13] .nil .nil)) (.node 1703 780 [2,2,3,5,13] .nil (.node 1859 780 [2,2,3,5,13] .nil (.node 1961 468 [2,2,3,3,13] (.node 1473 490 [2,5,7,7] (.node 1385 92 [2,2,23] (.node 1041 346 [2,173] (.node 1025 20 [2,2,5] .nil .nil) .nil) .nil) (.node 1921 56 [2,2,2,7] (.node 1891 60 [2,2,3,5] (.node 1349 630 [2,3,3,5,7] .nil (.node 1881 90 [2,3,3,5] (.node 941 940 [2,2,5,47] (.node 849 94 [2,47] .nil .nil) .nil) .nil)) .nil) .nil)) (.node 1975 780 [2,2,3,5,13] .nil (.node 2173 260 [2,2,5,13] (.node 1811 362 [2,181] .nil .nil) (.node 2257 180 [2,2,3,3,5] (.node 1981 282 [2,3,47] (.node 1403 660 [2,2,3,5,11] .nil (.node 1573 660 [2,2,3,5,11] (.node 787 786 [2,3,131] .nil (.node 1315 524 [2,2,131] .nil .nil)) (.node 1675 660 [2,2,3,5,11] .nil (.node 1771 330 [2,3,5,11] .nil (.node 1791 198 [2,3,3,11] .nil (.node 1809 198 [2,3,3,11] .nil (.node 1815 220 [2,2,5,11] .nil (.node 1825 180 [2,2,3,3,5] (.node 1603 228 [2,2,3,19] (.node 1253 534 [2,3,89] .nil .nil) (.node 1713 114 [2,3,19] .nil (.node 1737 96 [2,2,2,2,2,3] .nil (.node 1799 48 [2,2,2,2,3] .nil .nil)))) (.node 1893 90 [2,3,3,5] (.node 947 946 [2,11,43] .nil .nil) (.node 1925 60 [2,2,3,5] (.node 1779 148 [2,2,37] .nil .nil) (.node 1953 30 [2,3,5] (.node 1709 244 [2,2,61] (.node 1695 28 [2,2,7] .nil .nil) .nil) (.node 1963 60 [2,2,3,5] .nil (.node 1971 18 [2,3,3] .nil .nil))))))))))))) .nil) .nil))))))) (.node 2873 312 [2,2,2,3,13] (.node 2157 718 [2,359] (.node 2001 308 [2,2,7,11] (.node 1601 400 [2,2,2,2,5,5] (.node 1515 100 [2,2,5,5] .nil (.node 1581 40 [2,2,2,5] .nil .nil)) (.node 1875 500 [2,2,5,5,5] .nil .nil)) (.node 2113 44 [2,2,11] (.node 1409 704 [2,2,2,2,2,2,11] .nil .nil) .nil)) .nil) (.node 3081 156 [2,2,3,13] (.node 3025 220 [2,2,5,11] (.node 2653 378 [2,3,3,3,7] (.node 2215 884 [2,2,13,17] (.node 1577 738 [2,3,3,41] .nil .nil) .nil) (.node 2997 108 [2,2,3,3,3] (.node 1499 1498 [2,7,107] .nil .nil) .nil)) .nil) .nil)))) .nil) .nil) (.node 3781 198 [2,3,3,11] (.node 2521 1260 [2,2,3,3,5,7] (.node 1917 630 [2,3,3,5,7] .nil (.node 2105 420 [2,2,3,5,7] (.node 1579 526 [2,263] .nil .nil) (.node 2233 420 [2,2,3,5,7] (.node 1117 1116 [2,2,3,3,31] (.node 1095 36 [2,2,3,3] .nil .nil) (.node 1489 744 [2,2,2,3,31] (.node 1119 372 [2,2,3,31] .nil (.node 1455 48 [2,2,2,2,3] .nil .nil)) (.node 1865 372 [2,2,3,31] (.node 1401 466 [2,233] (.node 701 700 [2,2,5,5,7] .nil (.node 1051 350 [2,5,5,7] (.node 1011 42 [2,3,7] .nil .nil) (.node 1203 200 [2,2,2,5,5] .nil (.node 1207 280 [2,2,2,5,7] (.node 1197 18 [2,3,3] .nil .nil) (.node 1333 70 [2,5,7] (.node 1043 444 [2,2,3,37] .nil .nil) (.node 1375 100 [2,2,5,5] .nil (.node 1397 70 [2,5,7] .nil .nil))))))) .nil) .nil))) (.node 2353 180 [2,2,3,3,5] (.node 1773 588 [2,2,3,7,7] .nil (.node 2017 336 [2,2,2,2,3,7] (.node 1813 252 [2,2,3,3,7] (.node 907 906 [2,3,151] .nil .nil) (.node 1935 84 [2,2,3,7] .nil (.node 1995 36 [2,2,3,3] .nil .nil))) .nil)) (.node 2413 126 [2,3,3,7] (.node 1883 804 [2,2,3,67] .nil .nil) (.node 2431 120 [2,2,2,3,5] (.node 1793 810 [2,3,3,3,3,5] .nil (.node 2409 90 [2,3,3,5] (.node 1849 602 [2,7,43] (.node 1389 462 [2,3,7,11] .nil (.node 1765 88 [2,2,2,11] (.node 883 882 [2,3,3,7,7] (.node 817 126 [2,3,3,7] .nil .nil) (.node 1379 588 [2,2,3,7,7] .nil (.node 1591 252 [2,2,3,3,7] (.node 1177 530 [2,5,53] (.node 985 196 [2,2,7,7] (.node 739 246 [2,3,41] (.node 581 246 [2,3,41] .nil .nil) (.node 747 246 [2,3,41] .nil .nil)) (.node 1029 294 [2,3,7,7] .nil (.node 1131 84 [2,2,3,7] .nil (.node 1143 42 [2,3,7] .nil .nil)))) .nil) (.node 1653 252 [2,2,3,3,7] (.node 827 826 [2,7,59] .nil .nil) (.node 1685 84 [2,2,3,7] .nil (.node 1715 588 [2,2,3,7,7] .nil (.node 1729 36 [2,2,3,3] .nil (.node 1755 36 [2,2,3,3] .nil .nil)))))))) (.node 1827 84 [2,2,3,7] .nil .nil))) .nil) .nil)) (.node 2465 56 [2,2,2,7] (.node 2245 224 [2,2,2,2,2,7] (.node 1123 1122 [2,3,11,17] .nil (.node 2149 102 [2,3,17] (.node 1795 716 [2,2,179] .nil .nil) .nil)) .nil) (.node 2485 420 [2,2,3,5,7] (.node 1739 828 [2,2,3,3,23] .nil (.node 2457 36 [2,2,3,3] (.node 1229 1228 [2,2,307] .nil .nil) .nil)) .nil)))))))) (.node 3321 540 [2,2,3,3,3,5] (.node 2991 332 [2,2,83] (.node 2393 598 [2,13,23] (.node 1797 598 [2,13,23] .nil .nil) .nil) .nil) .nil)) (.node 3801 180 [2,2,3,3,5] (.node 1901 1900 [2,2,5,5,19] .nil .nil) (.node 3861 180 [2,2,3,3,5] (.node 1931 1930 [2,5,193] .nil .nil) (.node 3897 72 [2,2,2,3,3] (.node 1949 1948 [2,2,487] .nil .nil) .nil))))) .nil) (.node 713 55 [5,11] (.node 537 178 [2,89] (.node 269 268 [2,2,67] .nil .nil) .nil) (.node 4361 231 [3,7,11] (.node 3273 1090 [2,5,109] (.node 1637 1636 [2,2,409] .nil .nil) .nil) (.node 1169 249 [3,83] (.node 879 292 [2,2,73] .nil .nil) (.node 3337 805 [5,7,23] (.node 1669 1668 [2,2,3,139] .nil .nil) (.node 167 83 [83] .nil (.node 367 183 [3,61] .nil (.node 511 9 [3,3] .nil (.node 751 375 [3,5,5,5] .nil (.node 983 491 [491] .nil (.node 1279 639 [3,3,71] .nil (.node 1423 237 [3,79] .nil (.node 1583 791 [7,113] .nil (.node 1831 305 [5,61] .nil .nil))))))))))))))

private def forest1 : CertForest :=
  (.node 12457 1557 [3,3,173] (.node 6229 6228 [2,2,3,3,173] (.node 5195 2076 [2,2,3,173] (.node 4601 742 [2,7,53] (.node 4411 200 [2,2,2,5,5] (.node 3529 882 [2,3,3,7,7] (.node 3361 168 [2,2,2,3,7] (.node 2989 420 [2,2,3,5,7] (.node 1993 996 [2,2,3,83] (.node 1503 498 [2,3,83] .nil (.node 1989 24 [2,2,2,3] (.node 1707 284 [2,2,71] .nil .nil) .nil)) .nil) .nil) .nil) .nil) .nil) .nil) .nil) (.node 12145 2076 [2,2,3,173] (.node 9109 3036 [2,2,3,11,23] (.node 6073 3036 [2,2,3,11,23] (.node 4761 1518 [2,3,11,23] (.node 4633 140 [2,2,5,7] (.node 3865 772 [2,2,193] (.node 2901 966 [2,3,7,23] (.node 1451 1450 [2,5,5,29] .nil .nil) (.node 3601 276 [2,2,3,23] (.node 3553 360 [2,2,2,3,3,5] (.node 3109 444 [2,2,3,37] (.node 2899 444 [2,2,3,37] (.node 2641 414 [2,3,3,23] (.node 1983 660 [2,2,3,5,11] .nil (.node 2425 240 [2,2,2,2,3,5] (.node 1213 1212 [2,2,3,101] (.node 809 404 [2,2,101] .nil .nil) (.node 1821 606 [2,3,101] (.node 1537 364 [2,2,7,13] .nil (.node 1563 260 [2,2,5,13] .nil (.node 1643 260 [2,2,5,13] .nil (.node 1727 260 [2,2,5,13] .nil (.node 1749 260 [2,2,5,13] (.node 1657 92 [2,2,23] (.node 829 828 [2,2,3,3,23] (.node 611 276 [2,2,3,23] .nil (.node 695 276 [2,2,3,23] .nil (.node 819 12 [2,2,3] .nil .nil))) (.node 1269 414 [2,3,3,23] .nil (.node 1615 72 [2,2,2,3,3] .nil (.node 1635 36 [2,2,3,3] .nil (.node 1645 276 [2,2,3,23] .nil .nil))))) .nil) (.node 1763 140 [2,2,5,7] .nil (.node 1775 140 [2,2,5,7] .nil .nil))))))) .nil)) (.node 2471 264 [2,2,2,3,11] (.node 2281 190 [2,5,19] (.node 1719 570 [2,3,5,19] .nil (.node 2101 190 [2,5,19] (.node 1769 420 [2,2,3,5,7] (.node 1329 442 [2,13,17] (.node 997 332 [2,2,83] (.node 835 332 [2,2,83] .nil .nil) (.node 1163 166 [2,83] .nil .nil)) .nil) (.node 1899 210 [2,3,5,7] (.node 1753 146 [2,73] (.node 877 876 [2,2,3,73] .nil (.node 1465 292 [2,2,73] (.node 977 488 [2,2,2,61] (.node 733 244 [2,2,61] .nil .nil) (.node 1101 366 [2,3,61] (.node 943 220 [2,2,5,11] .nil .nil) .nil)) .nil)) .nil) (.node 1967 210 [2,3,5,7] .nil (.node 2009 420 [2,2,3,5,7] (.node 1509 502 [2,251] .nil .nil) .nil)))) (.node 2265 60 [2,2,3,5] (.node 1699 566 [2,283] .nil .nil) .nil))) .nil) (.node 2613 132 [2,2,3,11] (.node 1307 1306 [2,653] .nil .nil) .nil)))) .nil) (.node 2965 148 [2,2,37] (.node 1483 1482 [2,3,13,19] .nil .nil) (.node 3045 84 [2,2,3,7] (.node 1523 1522 [2,761] .nil .nil) .nil))) .nil) (.node 3589 144 [2,2,2,2,3,3] (.node 2491 1196 [2,2,13,23] (.node 1837 830 [2,5,83] (.node 1781 204 [2,2,3,17] .nil .nil) .nil) (.node 3445 156 [2,2,3,13] (.node 2297 1148 [2,2,7,41] (.node 1723 574 [2,7,41] .nil .nil) (.node 2953 492 [2,2,3,41] (.node 2905 492 [2,2,3,41] (.node 1453 1452 [2,2,3,11,11] (.node 1407 66 [2,3,11] .nil (.node 1449 66 [2,3,11] .nil .nil)) (.node 2737 264 [2,2,2,3,11] (.node 2701 36 [2,2,3,3] (.node 1919 900 [2,2,3,3,5,5] .nil (.node 2665 60 [2,2,3,5] (.node 1369 1332 [2,2,3,3,37] (.node 1083 342 [2,3,3,19] .nil (.node 1217 152 [2,2,2,19] (.node 1145 76 [2,2,19] (.node 1059 88 [2,2,2,11] .nil .nil) .nil) (.node 1299 72 [2,2,2,3,3] .nil (.node 1365 12 [2,2,3] (.node 1335 44 [2,2,11] .nil .nil) .nil)))) .nil) .nil)) .nil) .nil)) .nil) (.node 3237 492 [2,2,3,41] (.node 1619 1618 [2,809] .nil .nil) .nil))) .nil)) .nil)) .nil)) .nil) .nil) .nil) .nil) .nil) .nil)) (.node 4057 169 [13,13] (.node 2197 2028 [2,2,3,13,13] (.node 1835 732 [2,2,3,61] .nil .nil) (.node 3385 676 [2,2,13,13] (.node 1693 1692 [2,2,3,3,47] (.node 1129 564 [2,2,3,47] (.node 1105 24 [2,2,2,3] (.node 973 138 [2,3,23] (.node 729 486 [2,3,3,3,3,3] .nil (.node 815 324 [2,2,3,3,3,3] .nil (.node 945 36 [2,2,3,3] .nil (.node 949 36 [2,2,3,3] .nil .nil)))) (.node 987 138 [2,3,23] .nil (.node 1013 92 [2,2,23] .nil .nil))) .nil) (.node 1665 36 [2,2,3,3] (.node 1613 52 [2,2,13] .nil .nil) .nil)) .nil) .nil)) (.node 73 9 [3,3] (.node 37 36 [2,2,3,3] (.node 19 18 [2,3,3] .nil (.node 27 18 [2,3,3] .nil (.node 35 12 [2,2,3] .nil .nil))) (.node 57 18 [2,3,3] (.node 29 28 [2,2,7] .nil (.node 43 14 [2,7] .nil (.node 51 8 [2,2,2] .nil .nil))) (.node 65 12 [2,2,3] .nil .nil))) (.node 631 45 [3,3,5] (.node 539 210 [2,3,5,7] .nil (.node 589 90 [2,3,3,5] (.node 559 84 [2,2,3,7] .nil (.node 565 28 [2,2,7] .nil (.node 585 12 [2,2,3] (.node 293 292 [2,2,73] .nil .nil) .nil))) (.node 627 90 [2,3,3,5] .nil .nil))) (.node 1567 783 [3,3,3,29] (.node 1121 522 [2,3,3,29] (.node 1065 140 [2,2,5,7] .nil (.node 1075 140 [2,2,5,7] .nil .nil)) (.node 1539 54 [2,3,3,3] .nil .nil)) (.node 271 135 [3,3,3,5] (.node 209 90 [2,3,3,5] (.node 157 52 [2,2,13] .nil (.node 159 52 [2,2,13] .nil .nil)) .nil) (.node 2401 1029 [3,7,7,7] (.node 2121 300 [2,2,3,5,5] (.node 1061 1060 [2,2,5,53] .nil (.node 1819 424 [2,2,2,53] .nil .nil)) .nil) (.node 2593 81 [3,3,3,3] (.node 2565 36 [2,2,3,3] (.node 1283 1282 [2,641] .nil .nil) .nil) (.node 233 29 [29] (.node 177 58 [2,29] .nil .nil) (.node 1673 357 [3,7,17] (.node 1257 418 [2,11,19] .nil .nil) (.node 31 5 [5] .nil (.node 191 95 [5,19] .nil (.node 383 191 [191] .nil (.node 599 299 [13,23] .nil (.node 823 411 [3,137] .nil (.node 1039 519 [3,173] .nil (.node 1289 161 [7,23] .nil (.node 1439 719 [719] .nil (.node 1607 803 [11,73] .nil (.node 1847 923 [13,71] .nil .nil))))))))))))))))))))

private def forest2 : CertForest :=
  (.node 2449 195 [3,5,13] (.node 1839 612 [2,2,3,3,17] .nil (.node 2329 136 [2,2,2,17] (.node 1945 388 [2,2,97] (.node 1297 648 [2,2,2,3,3,3,3] (.node 1141 162 [2,3,3,3,3] (.node 761 380 [2,2,5,19] (.node 573 190 [2,5,19] .nil (.node 687 76 [2,2,19] .nil .nil)) (.node 955 380 [2,2,5,19] (.node 749 318 [2,3,53] (.node 685 68 [2,2,17] (.node 361 342 [2,3,3,19] (.node 181 180 [2,2,3,3,5] (.node 143 60 [2,2,3,5] .nil (.node 165 20 [2,2,5] (.node 83 82 [2,41] .nil .nil) (.node 171 18 [2,3,3] .nil (.node 175 60 [2,2,3,5] .nil .nil)))) (.node 297 90 [2,3,3,5] (.node 149 148 [2,2,37] .nil .nil) (.node 305 60 [2,2,3,5] (.node 229 76 [2,2,19] .nil .nil) (.node 323 72 [2,2,2,3,3] .nil (.node 325 60 [2,2,3,5] (.node 163 162 [2,3,3,3,3] .nil (.node 243 162 [2,3,3,3,3] .nil (.node 315 12 [2,2,3] .nil .nil))) (.node 327 36 [2,2,3,3] .nil (.node 331 30 [2,3,5] (.node 253 110 [2,5,11] (.node 203 84 [2,2,3,7] .nil (.node 245 84 [2,2,3,7] .nil (.node 247 36 [2,2,3,3] .nil .nil))) .nil) (.node 333 36 [2,2,3,3] .nil (.node 351 36 [2,2,3,3] (.node 281 70 [2,5,7] (.node 213 70 [2,5,7] (.node 107 106 [2,53] .nil .nil) (.node 275 20 [2,2,5] .nil .nil)) (.node 341 10 [2,5] .nil .nil)) (.node 357 24 [2,2,2,3] (.node 179 178 [2,89] .nil .nil) .nil)))))))))) (.node 571 114 [2,3,19] .nil (.node 665 36 [2,2,3,3] (.node 499 166 [2,83] .nil (.node 501 166 [2,83] .nil .nil)) .nil))) .nil) .nil) (.node 1085 60 [2,2,3,5] .nil .nil))) (.node 1215 324 [2,2,3,3,3,3] .nil (.node 1241 72 [2,2,2,3,3] (.node 933 310 [2,5,31] (.node 467 466 [2,233] .nil .nil) .nil) (.node 1261 48 [2,2,2,2,3] (.node 923 420 [2,2,3,5,7] .nil (.node 1055 420 [2,2,3,5,7] .nil (.node 1073 252 [2,2,3,3,7] (.node 807 268 [2,2,67] .nil .nil) (.node 1107 180 [2,2,3,3,5] .nil (.node 1147 180 [2,2,3,3,5] .nil (.node 1159 180 [2,2,3,3,5] .nil (.node 1161 126 [2,3,3,7] (.node 1003 232 [2,2,2,29] .nil .nil) (.node 1189 140 [2,2,5,7] (.node 851 396 [2,2,3,3,11] .nil (.node 995 396 [2,2,3,3,11] .nil (.node 1157 132 [2,2,3,11] .nil .nil))) (.node 1199 180 [2,2,3,3,5] .nil (.node 1209 60 [2,2,3,5] .nil (.node 1221 180 [2,2,3,3,5] .nil (.node 1225 420 [2,2,3,5,7] (.node 613 612 [2,2,3,3,17] (.node 409 204 [2,2,3,17] (.node 289 136 [2,2,2,17] (.node 193 96 [2,2,2,2,2,3] .nil (.node 259 36 [2,2,3,3] .nil (.node 285 36 [2,2,3,3] .nil .nil))) (.node 307 102 [2,3,17] .nil (.node 309 102 [2,3,17] .nil .nil))) (.node 515 204 [2,2,3,17] .nil .nil)) (.node 1205 24 [2,2,2,3] .nil .nil)) (.node 1235 36 [2,2,3,3] .nil (.node 1243 140 [2,2,5,7] (.node 893 414 [2,3,3,23] .nil .nil) (.node 1247 28 [2,2,7] .nil .nil))))))))))))))) (.node 1285 16 [2,2,2,2] (.node 857 428 [2,2,107] (.node 643 214 [2,107] .nil .nil) .nil) (.node 1295 36 [2,2,3,3] .nil .nil)))))) (.node 1459 486 [2,3,3,3,3,3] .nil (.node 1461 486 [2,3,3,3,3,3] (.node 1317 146 [2,73] (.node 659 658 [2,7,47] .nil .nil) .nil) (.node 1887 72 [2,2,2,3,3] .nil .nil)))) .nil) .nil)) (.node 1561 111 [3,37] (.node 1179 390 [2,3,5,13] .nil (.node 1325 260 [2,2,5,13] .nil (.node 1343 312 [2,2,2,3,13] .nil (.node 1413 156 [2,2,3,13] .nil (.node 1441 130 [2,5,13] (.node 1153 288 [2,2,2,2,2,3,3] (.node 769 384 [2,2,2,2,2,2,2,3] (.node 765 24 [2,2,2,3] .nil .nil) .nil) (.node 1267 180 [2,2,3,3,5] .nil (.node 1351 96 [2,2,2,2,2,3] .nil (.node 1395 60 [2,2,3,5] .nil (.node 1417 36 [2,2,3,3] (.node 709 708 [2,2,3,59] .nil (.node 1181 236 [2,2,59] .nil .nil)) (.node 1425 180 [2,2,3,3,5] (.node 1069 356 [2,2,89] (.node 895 356 [2,2,89] .nil .nil) .nil) (.node 1435 60 [2,2,3,5] .nil .nil))))))) (.node 1521 156 [2,2,3,13] .nil (.node 1525 60 [2,2,3,5] .nil (.node 1547 24 [2,2,2,3] .nil .nil)))))))) (.node 16729 697 [17,41] (.node 13945 2788 [2,2,17,41] (.node 12961 996 [2,2,3,83] (.node 8641 4320 [2,2,2,2,2,3,3,3,5] (.node 8569 180 [2,2,3,3,5] (.node 8541 36 [2,2,3,3] (.node 7321 1220 [2,2,5,61] (.node 3721 3660 [2,2,3,5,61] (.node 1861 1860 [2,2,3,5,31] (.node 1555 620 [2,2,5,31] .nil (.node 1845 60 [2,2,3,5] .nil .nil)) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) (.node 1457 115 [5,23] (.node 1093 364 [2,2,7,13] (.node 547 546 [2,3,7,13] .nil (.node 939 156 [2,2,3,13] .nil (.node 1015 84 [2,2,3,7] .nil (.node 1017 84 [2,2,3,7] (.node 509 508 [2,2,127] .nil .nil) (.node 1027 156 [2,2,3,13] .nil .nil))))) .nil) (.node 1721 215 [5,43] (.node 1705 20 [2,2,5] (.node 853 852 [2,2,3,71] (.node 569 284 [2,2,71] .nil .nil) (.node 1687 24 [2,2,2,3] .nil .nil)) .nil) (.node 889 21 [3,7] (.node 745 148 [2,2,37] (.node 373 372 [2,2,3,31] .nil (.node 723 24 [2,2,2,3] .nil .nil)) .nil) (.node 3391 113 [113] (.node 2497 1130 [2,5,113] (.node 2385 156 [2,2,3,13] (.node 1789 596 [2,2,149] .nil .nil) .nil) .nil) (.node 2671 445 [5,89] (.node 1969 890 [2,5,89] (.node 1743 246 [2,3,41] .nil .nil) .nil) (.node 329 69 [3,23] (.node 249 82 [2,41] .nil .nil) (.node 1841 393 [3,131] (.node 1383 460 [2,2,5,23] .nil .nil) (.node 47 23 [23] .nil (.node 223 37 [37] .nil (.node 431 43 [43] .nil (.node 607 303 [3,101] .nil (.node 839 419 [419] .nil (.node 1063 531 [3,3,59] .nil (.node 1303 651 [3,7,31] .nil (.node 1447 723 [3,241] .nil (.node 1631 87 [3,29] .nil (.node 1871 935 [5,11,17] .nil .nil))))))))))))))))))))

private def forest3 : CertForest :=
  (.node 4201 525 [3,5,5,7] (.node 2801 1400 [2,2,2,5,5,7] (.node 2761 50 [2,5,5] (.node 1381 1380 [2,2,3,5,23] (.node 1175 460 [2,2,5,23] .nil (.node 1251 138 [2,3,23] .nil (.node 1321 60 [2,2,3,5] (.node 661 660 [2,2,3,5,11] (.node 575 220 [2,2,5,11] .nil (.node 603 66 [2,3,11] .nil (.node 605 220 [2,2,5,11] .nil (.node 651 30 [2,3,5] .nil .nil)))) (.node 1089 330 [2,3,5,11] .nil (.node 1139 264 [2,2,2,3,11] .nil (.node 1265 220 [2,2,5,11] (.node 951 316 [2,2,79] .nil .nil) (.node 1281 60 [2,2,3,5] (.node 1271 20 [2,2,5] .nil (.node 1275 40 [2,2,2,5] .nil .nil)) (.node 1287 60 [2,2,3,5] .nil (.node 1309 120 [2,2,2,3,5] .nil .nil))))))) (.node 1359 30 [2,3,5] .nil .nil)))) (.node 2305 460 [2,2,5,23] (.node 2289 36 [2,2,3,3] (.node 2003 286 [2,11,13] (.node 1851 154 [2,7,11] (.node 1481 370 [2,5,37] .nil (.node 1777 74 [2,37] (.node 1341 444 [2,2,3,37] .nil .nil) (.node 1803 50 [2,5,5] .nil .nil))) .nil) .nil) .nil) (.node 2585 460 [2,2,5,23] (.node 1941 646 [2,17,19] .nil .nil) (.node 2745 60 [2,2,3,5] (.node 1373 1372 [2,2,7,7,7] .nil .nil) .nil)))) .nil) (.node 4141 100 [2,2,5,5] (.node 3753 414 [2,3,3,23] (.node 1877 1876 [2,2,7,67] .nil (.node 3741 28 [2,2,7] (.node 3151 748 [2,2,11,17] (.node 3091 70 [2,5,7] (.node 2473 618 [2,3,103] (.node 1237 1236 [2,2,3,103] (.node 619 618 [2,3,103] .nil .nil) (.node 1857 618 [2,3,103] .nil .nil)) .nil) .nil) (.node 3565 220 [2,2,5,11] (.node 2377 1188 [2,2,3,3,3,11] (.node 1863 594 [2,3,3,3,11] .nil (.node 2185 396 [2,2,3,3,11] (.node 1641 546 [2,3,7,13] (.node 821 820 [2,2,5,41] .nil (.node 1411 328 [2,2,2,41] .nil .nil)) (.node 2041 156 [2,2,3,13] (.node 1361 680 [2,2,2,5,17] (.node 1021 340 [2,2,5,17] (.node 921 102 [2,3,17] (.node 461 460 [2,2,5,23] (.node 451 20 [2,2,5] .nil .nil) (.node 691 230 [2,5,23] (.node 517 230 [2,5,23] .nil .nil) (.node 799 184 [2,2,2,23] .nil (.node 831 92 [2,2,23] .nil .nil)))) (.node 927 102 [2,3,17] .nil (.node 953 68 [2,2,17] (.node 717 238 [2,7,17] .nil (.node 867 136 [2,2,2,17] .nil .nil)) (.node 959 204 [2,2,3,17] .nil (.node 975 60 [2,2,3,5] .nil (.node 993 30 [2,3,5] .nil (.node 1001 60 [2,2,3,5] (.node 625 500 [2,2,5,5,5] (.node 477 156 [2,2,3,13] (.node 411 68 [2,2,17] .nil .nil) (.node 507 156 [2,2,3,13] .nil .nil)) .nil) .nil))))))) (.node 1353 20 [2,2,5] (.node 677 676 [2,2,13,13] .nil .nil) .nil)) (.node 1751 408 [2,2,2,3,17] .nil .nil)) (.node 2169 24 [2,2,2,3] (.node 1627 542 [2,271] .nil .nil) .nil))) (.node 2345 132 [2,2,3,11] (.node 1761 586 [2,293] (.node 1725 220 [2,2,5,11] .nil .nil) .nil) .nil))) .nil) .nil)) .nil)) .nil) .nil)) (.node 3241 231 [3,7,11] (.node 1621 1620 [2,2,3,3,3,3,5] (.node 1355 540 [2,2,3,3,3,5] .nil (.node 1467 162 [2,3,3,3,3] .nil (.node 1485 180 [2,2,3,3,5] .nil (.node 1517 180 [2,2,3,3,5] .nil (.node 1575 60 [2,2,3,5] .nil (.node 1599 60 [2,2,3,5] .nil .nil)))))) (.node 2161 1080 [2,2,2,3,3,3,5] (.node 1623 540 [2,2,3,3,3,5] .nil (.node 1991 180 [2,2,3,3,5] .nil (.node 2025 540 [2,2,3,3,3,5] (.node 1587 506 [2,11,23] .nil (.node 1955 88 [2,2,2,11] .nil (.node 1985 44 [2,2,11] (.node 1923 64 [2,2,2,2,2,2] .nil .nil) .nil))) (.node 2035 180 [2,2,3,3,5] (.node 1589 678 [2,3,113] .nil .nil) .nil)))) (.node 2705 540 [2,2,3,3,3,5] (.node 2031 676 [2,2,13,13] (.node 1829 290 [2,5,29] .nil (.node 1947 290 [2,5,29] .nil .nil)) .nil) (.node 3097 162 [2,3,3,3,3] (.node 1549 1548 [2,2,3,3,43] (.node 1211 516 [2,2,3,43] .nil (.node 1533 18 [2,3,3] .nil .nil)) .nil) .nil)))) (.node 11753 99 [3,3,11] (.node 8817 2938 [2,13,113] (.node 8353 464 [2,2,2,2,29] (.node 7309 1044 [2,2,3,3,29] (.node 6631 1044 [2,2,3,3,29] (.node 4873 2210 [2,5,13,17] (.node 2437 2436 [2,2,3,7,29] (.node 1711 812 [2,2,7,29] .nil (.node 2301 348 [2,2,3,29] (.node 1927 460 [2,2,5,23] .nil .nil) (.node 2373 84 [2,2,3,7] (.node 1187 1186 [2,593] .nil .nil) .nil))) (.node 4537 348 [2,2,3,29] (.node 2269 2268 [2,2,3,3,3,3,7] (.node 1895 756 [2,2,3,3,3,7] .nil .nil) .nil) .nil)) .nil) .nil) .nil) .nil) .nil) (.node 4681 15 [3,5] (.node 4585 780 [2,2,3,5,13] (.node 2293 2292 [2,2,3,191] (.node 1915 764 [2,2,191] (.node 1357 638 [2,11,29] (.node 1135 452 [2,2,113] .nil .nil) (.node 1869 66 [2,3,11] .nil .nil)) .nil) (.node 3821 764 [2,2,191] (.node 3813 20 [2,2,5] (.node 1907 1906 [2,953] .nil .nil) .nil) .nil)) .nil) (.node 991 495 [3,3,5,11] (.node 737 330 [2,3,5,11] (.node 705 92 [2,2,23] (.node 641 64 [2,2,2,2,2,2] .nil (.node 683 22 [2,11] .nil .nil)) .nil) (.node 847 330 [2,3,5,11] .nil (.node 979 110 [2,5,11] .nil .nil))) (.node 1057 15 [3,5] (.node 965 96 [2,2,2,2,2,3] .nil (.node 1005 132 [2,2,3,11] .nil (.node 1035 132 [2,2,3,11] .nil .nil))) (.node 5689 711 [3,3,79] (.node 3793 1896 [2,2,2,3,79] (.node 2853 948 [2,2,3,79] (.node 1427 1426 [2,23,31] .nil .nil) .nil) .nil) (.node 3353 717 [3,239] (.node 2517 838 [2,419] (.node 1259 1258 [2,17,37] .nil .nil) .nil) (.node 911 91 [7,13] (.node 843 70 [2,5,7] .nil .nil) (.node 1913 239 [239] (.node 1437 478 [2,239] .nil .nil) (.node 71 35 [5,7] .nil (.node 239 119 [7,17] .nil (.node 439 73 [73] .nil (.node 623 33 [3,11] .nil (.node 863 431 [431] .nil (.node 1087 543 [3,181] .nil (.node 1319 659 [659] .nil (.node 1487 743 [743] .nil (.node 1663 831 [3,277] .nil (.node 1879 939 [3,313] .nil .nil))))))))))))))))))))

private def forest4 : CertForest :=
  (.node 1801 25 [5,5] (.node 1625 300 [2,2,3,5,5] (.node 841 812 [2,2,7,29] (.node 421 420 [2,2,3,5,7] (.node 211 210 [2,3,5,7] .nil (.node 319 140 [2,2,5,7] .nil (.node 355 140 [2,2,5,7] .nil (.node 369 60 [2,2,3,5] (.node 277 92 [2,2,23] (.node 139 138 [2,3,23] .nil (.node 235 92 [2,2,23] (.node 219 18 [2,3,3] .nil .nil) (.node 273 12 [2,2,3] (.node 257 16 [2,2,2,2] (.node 255 8 [2,2,2] .nil .nil) .nil) .nil))) .nil) (.node 377 84 [2,2,3,7] (.node 283 94 [2,47] .nil .nil) (.node 385 60 [2,2,3,5] .nil (.node 387 42 [2,3,7] .nil (.node 403 60 [2,2,3,5] .nil .nil)))))))) (.node 633 210 [2,3,5,7] (.node 317 316 [2,2,79] .nil .nil) (.node 639 210 [2,3,5,7] .nil (.node 725 140 [2,2,5,7] .nil (.node 781 70 [2,5,7] (.node 521 260 [2,2,5,13] (.node 393 130 [2,5,13] (.node 197 196 [2,2,7,7] .nil (.node 381 14 [2,7] .nil .nil)) (.node 471 52 [2,2,13] .nil .nil)) (.node 583 260 [2,2,5,13] .nil (.node 655 260 [2,2,5,13] .nil (.node 689 156 [2,2,3,13] (.node 519 172 [2,2,43] .nil .nil) (.node 711 78 [2,3,13] .nil (.node 755 60 [2,2,3,5] (.node 699 58 [2,29] .nil .nil) (.node 775 20 [2,2,5] .nil .nil))))))) (.node 791 84 [2,2,3,7] .nil (.node 793 60 [2,2,3,5] (.node 597 198 [2,3,3,11] .nil (.node 621 198 [2,3,3,11] (.node 615 20 [2,2,5] .nil .nil) (.node 763 36 [2,2,3,3] .nil (.node 777 36 [2,2,3,3] (.node 389 388 [2,2,97] .nil .nil) .nil)))) (.node 825 20 [2,2,5] .nil (.node 833 168 [2,2,2,3,7] (.node 785 52 [2,2,13] (.node 591 196 [2,2,7,7] .nil (.node 731 56 [2,2,2,7] .nil (.node 771 16 [2,2,2,2] (.node 617 154 [2,7,11] .nil (.node 759 110 [2,5,11] .nil .nil)) .nil))) (.node 795 52 [2,2,13] .nil .nil)) .nil))))))))) .nil) (.node 1629 180 [2,2,3,3,5] .nil (.node 1647 180 [2,2,3,3,5] .nil (.node 1683 120 [2,2,2,3,5] .nil (.node 1717 200 [2,2,2,5,5] (.node 859 858 [2,3,11,13] (.node 801 66 [2,3,11] (.node 753 50 [2,5,5] .nil .nil) .nil) (.node 1219 572 [2,2,11,13] .nil (.node 1565 156 [2,2,3,13] .nil (.node 1659 78 [2,3,13] .nil .nil)))) (.node 1757 150 [2,3,5,5] .nil (.node 1767 90 [2,3,3,5] .nil (.node 1785 24 [2,2,2,3] .nil .nil)))))))) (.node 721 51 [3,17] (.node 543 180 [2,2,3,3,5] .nil (.node 577 144 [2,2,2,2,3,3] (.node 545 36 [2,2,3,3] .nil (.node 555 36 [2,2,3,3] .nil .nil)) (.node 671 60 [2,2,3,5] .nil (.node 673 48 [2,2,2,2,3] (.node 449 224 [2,2,2,2,2,7] (.node 435 28 [2,2,7] .nil .nil) (.node 579 96 [2,2,2,2,2,3] .nil (.node 609 84 [2,2,3,7] .nil (.node 637 84 [2,2,3,7] (.node 535 212 [2,2,53] .nil .nil) (.node 645 28 [2,2,7] (.node 635 28 [2,2,7] .nil .nil) (.node 663 24 [2,2,2,3] .nil .nil)))))) (.node 675 180 [2,2,3,3,5] .nil (.node 679 48 [2,2,2,2,3] .nil (.node 693 30 [2,3,5] (.node 347 346 [2,173] .nil .nil) (.node 697 40 [2,2,2,5] (.node 349 348 [2,2,3,29] (.node 295 116 [2,2,29] .nil .nil) (.node 531 174 [2,3,29] .nil .nil)) (.node 703 36 [2,2,3,3] .nil (.node 715 60 [2,2,3,5] .nil .nil)))))))))) (.node 11471 155 [5,31] (.node 11161 310 [2,5,31] (.node 10825 360 [2,2,2,3,3,5] (.node 8121 2706 [2,3,11,41] (.node 8041 280 [2,2,2,5,7] (.node 4021 4020 [2,2,3,5,67] (.node 2959 1340 [2,2,5,67] (.node 2857 102 [2,3,17] (.node 2601 408 [2,2,2,3,17] (.node 1301 1300 [2,2,5,5,13] (.node 1255 100 [2,2,5,5] .nil .nil) .nil) .nil) .nil) (.node 3217 804 [2,2,3,67] (.node 2421 804 [2,2,3,67] (.node 1331 1210 [2,5,11,11] .nil (.node 2181 242 [2,11,11] (.node 1091 1090 [2,5,109] .nil .nil) (.node 2225 220 [2,2,5,11] (.node 1671 556 [2,2,139] .nil .nil) .nil))) .nil) .nil)) .nil) .nil) .nil) .nil) .nil) (.node 7351 525 [3,5,5,7] (.node 5881 1470 [2,3,5,7,7] (.node 5401 490 [2,5,7,7] (.node 5149 270 [2,3,3,3,5] (.node 3433 1716 [2,2,3,11,13] (.node 2577 858 [2,3,11,13] (.node 1933 644 [2,2,7,23] (.node 1363 644 [2,2,7,23] .nil (.node 1807 276 [2,2,3,23] .nil (.node 1833 276 [2,2,3,23] .nil (.node 1885 84 [2,2,3,7] .nil (.node 1905 28 [2,2,7] .nil (.node 1911 84 [2,2,3,7] .nil .nil)))))) .nil) .nil) .nil) .nil) .nil) .nil) (.node 7993 999 [3,3,3,37] (.node 6845 1332 [2,2,3,3,37] (.node 3481 3422 [2,29,59] (.node 1741 1740 [2,2,3,5,29] (.node 1475 580 [2,2,5,29] .nil .nil) (.node 3141 348 [2,2,3,29] (.node 1571 1570 [2,5,157] .nil .nil) (.node 3465 60 [2,2,3,5] (.node 1733 1732 [2,2,433] .nil .nil) .nil))) .nil) .nil) (.node 4249 303 [3,101] (.node 3545 708 [2,2,3,59] (.node 2661 886 [2,443] (.node 2129 532 [2,2,7,19] (.node 1597 532 [2,2,7,19] .nil .nil) .nil) .nil) .nil) (.node 1609 201 [3,67] (.node 1345 268 [2,2,67] (.node 1305 84 [2,2,3,7] (.node 653 652 [2,2,163] .nil .nil) .nil) .nil) (.node 8953 639 [3,3,71] (.node 7465 1492 [2,2,373] (.node 3733 3732 [2,2,3,311] (.node 1867 1866 [2,3,311] .nil .nil) .nil) .nil) (.node 4193 897 [3,13,23] (.node 3945 524 [2,2,131] (.node 1973 1972 [2,2,17,29] .nil .nil) .nil) (.node 1031 515 [5,103] (.node 1023 10 [2,5] .nil .nil) (.node 2143 51 [3,17] (.node 1957 306 [2,3,3,17] .nil .nil) (.node 79 39 [3,13] .nil (.node 263 131 [131] .nil (.node 479 239 [239] .nil (.node 647 323 [17,19] .nil (.node 881 55 [5,11] .nil (.node 1103 29 [29] .nil (.node 1327 221 [13,17] .nil (.node 1511 755 [5,151] .nil (.node 1679 99 [3,3,11] .nil (.node 1951 975 [3,5,5,13] .nil .nil)))))))))))))))))))))

private def forest5 : CertForest :=
  (.node 529 253 [11,23] (.node 469 66 [2,3,11] (.node 313 156 [2,2,3,13] (.node 169 156 [2,2,3,13] (.node 145 28 [2,2,7] (.node 97 48 [2,2,2,2,3] (.node 91 12 [2,2,3] (.node 77 30 [2,3,5] .nil .nil) .nil) (.node 109 36 [2,2,3,3] (.node 81 54 [2,3,3,3] (.node 75 20 [2,2,5] .nil .nil) (.node 95 36 [2,2,3,3] .nil (.node 105 12 [2,2,3] (.node 53 52 [2,2,13] .nil .nil) .nil))) (.node 111 36 [2,2,3,3] .nil (.node 133 18 [2,3,3] (.node 67 66 [2,3,11] (.node 63 6 [2,3] .nil .nil) (.node 115 44 [2,2,11] .nil .nil)) (.node 135 36 [2,2,3,3] .nil .nil))))) (.node 147 42 [2,3,7] .nil (.node 153 24 [2,2,2,3] .nil .nil))) (.node 237 78 [2,3,13] .nil (.node 265 52 [2,2,13] (.node 201 66 [2,3,11] (.node 101 100 [2,2,5,5] (.node 93 10 [2,5] .nil .nil) (.node 125 100 [2,2,5,5] .nil (.node 187 40 [2,2,2,5] .nil .nil))) (.node 207 66 [2,3,11] .nil (.node 241 24 [2,2,2,3] (.node 183 60 [2,2,3,5] .nil (.node 221 24 [2,2,2,3] (.node 121 110 [2,5,11] (.node 61 60 [2,2,3,5] (.node 41 20 [2,2,5] (.node 25 20 [2,2,5] (.node 13 12 [2,2,3] (.node 9 6 [2,3] (.node 5 4 [2,2] (.node 3 2 [2] .nil .nil) .nil) .nil) (.node 17 8 [2,2,2] (.node 15 4 [2,2] .nil .nil) (.node 21 6 [2,3] (.node 11 10 [2,5] .nil .nil) .nil))) (.node 33 10 [2,5] .nil .nil)) (.node 55 20 [2,2,5] .nil .nil)) (.node 99 30 [2,3,5] .nil (.node 117 12 [2,2,3] (.node 59 58 [2,29] .nil .nil) (.node 119 24 [2,2,2,3] .nil .nil)))) (.node 205 20 [2,2,5] (.node 137 68 [2,2,17] .nil (.node 195 12 [2,2,3] .nil .nil)) .nil)) (.node 225 60 [2,2,3,5] (.node 215 28 [2,2,7] .nil .nil) (.node 231 30 [2,3,5] .nil .nil)))) .nil))) .nil))) (.node 371 156 [2,2,3,13] .nil (.node 395 156 [2,2,3,13] .nil .nil))) (.node 483 66 [2,3,11] .nil (.node 485 48 [2,2,2,2,3] (.node 445 44 [2,2,11] .nil .nil) .nil))) (.node 31129 2223 [3,3,13,19] (.node 25945 5188 [2,2,1297] (.node 19881 6486 [2,3,23,47] (.node 17041 2840 [2,2,2,5,71] (.node 14917 2130 [2,3,5,71] (.node 14301 678 [2,3,113] (.node 13231 1300 [2,2,5,5,13] (.node 9329 4410 [2,3,3,5,7,7] (.node 6997 2332 [2,2,11,53] (.node 3499 3498 [2,3,11,53] (.node 2461 1166 [2,11,53] (.node 1681 820 [2,2,5,41] (.node 1263 420 [2,2,3,5,7] .nil (.node 1477 210 [2,3,5,7] (.node 1079 492 [2,2,3,41] (.node 989 154 [2,7,11] .nil .nil) (.node 1443 36 [2,2,3,3] .nil .nil)) (.node 1491 210 [2,3,5,7] (.node 1193 298 [2,149] .nil .nil) (.node 1595 140 [2,2,5,7] .nil (.node 1617 210 [2,3,5,7] .nil (.node 1649 48 [2,2,2,2,3] .nil (.node 1651 84 [2,2,3,7] .nil (.node 1655 60 [2,2,3,5] .nil (.node 1661 30 [2,3,5] (.node 1497 166 [2,83] (.node 1445 136 [2,2,2,17] (.node 1371 76 [2,2,19] (.node 1097 274 [2,137] .nil .nil) .nil) .nil) .nil) (.node 1677 84 [2,2,3,7] .nil .nil)))))))))) (.node 2217 246 [2,3,41] (.node 1109 1108 [2,2,277] .nil .nil) .nil)) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) (.node 8401 135 [3,3,3,5] (.node 8005 400 [2,2,2,2,5,5] (.node 4003 4002 [2,3,23,29] (.node 2773 1334 [2,23,29] (.node 1943 924 [2,2,3,7,11] .nil (.node 2553 396 [2,2,3,3,11] (.node 1277 1276 [2,2,11,29] (.node 1165 116 [2,2,29] (.node 971 194 [2,97] .nil .nil) .nil) .nil) (.node 2581 308 [2,2,7,11] (.node 1291 1290 [2,3,5,43] (.node 1033 258 [2,3,43] (.node 865 172 [2,2,43] (.node 855 36 [2,2,3,3] .nil .nil) .nil) .nil) (.node 1903 860 [2,2,5,43] .nil (.node 2249 516 [2,2,3,43] (.node 1689 562 [2,281] .nil .nil) .nil))) .nil))) .nil) .nil) .nil) (.node 5041 2485 [5,7,71] (.node 4753 336 [2,2,2,2,3,7] (.node 3169 1584 [2,2,2,2,3,3,11] (.node 2985 396 [2,2,3,3,11] (.node 1493 1492 [2,2,373] .nil .nil) (.node 3145 72 [2,2,2,3,3] (.node 2361 786 [2,3,131] (.node 1889 472 [2,2,2,59] .nil .nil) .nil) .nil)) .nil) (.node 4777 280 [2,2,2,5,7] (.node 3985 796 [2,2,199] (.node 3493 498 [2,3,83] (.node 1747 1746 [2,3,3,97] (.node 1553 194 [2,97] (.node 1167 388 [2,2,97] .nil .nil) .nil) .nil) .nil) .nil) .nil)) (.node 26791 549 [3,3,61] (.node 19657 8930 [2,5,19,47] (.node 19145 1092 [2,2,3,7,13] (.node 14361 4786 [2,2393] (.node 10771 3590 [2,5,359] (.node 7909 3590 [2,5,359] (.node 5273 2636 [2,2,659] (.node 3957 1318 [2,659] (.node 1979 1978 [2,23,43] .nil .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) (.node 4951 2475 [3,3,5,5,11] (.node 4807 990 [2,3,3,5,11] (.node 3401 1602 [2,3,3,89] (.node 3333 100 [2,2,5,5] (.node 1667 1666 [2,7,7,17] .nil .nil) .nil) .nil) .nil) (.node 1633 385 [5,7,11] (.node 1535 204 [2,2,3,17] .nil (.node 1545 204 [2,2,3,17] (.node 773 772 [2,2,193] .nil .nil) .nil)) (.node 49 21 [3,7] (.node 39 12 [2,2,3] .nil (.node 45 12 [2,2,3] .nil .nil)) (.node 961 155 [5,31] (.node 915 60 [2,2,3,5] .nil (.node 935 40 [2,2,2,5] .nil .nil)) (.node 4841 1173 [3,17,23] (.node 3993 1210 [2,5,11,11] (.node 1997 1996 [2,2,499] .nil .nil) .nil) (.node 2209 1081 [23,47] (.node 1939 276 [2,2,3,23] .nil .nil) (.node 103 51 [3,17] .nil (.node 311 155 [5,31] .nil (.node 487 243 [3,3,3,3,3] .nil (.node 719 359 [359] .nil (.node 887 443 [443] .nil (.node 1127 231 [3,7,11] .nil (.node 1337 285 [3,5,19] .nil (.node 1519 105 [3,5,7] .nil (.node 1759 879 [3,293] .nil (.node 1999 333 [3,3,37] .nil .nil)))))))))))))))))))))

private def forest6 : CertForest :=
  (.node 1897 135 [3,3,3,5] (.node 1585 316 [2,2,79] (.node 1495 132 [2,2,3,11] .nil (.node 1513 88 [2,2,2,11] (.node 757 756 [2,2,3,3,3,7] (.node 379 378 [2,3,3,3,7] .nil (.node 551 252 [2,2,3,3,7] .nil (.node 735 84 [2,2,3,7] .nil (.node 741 36 [2,2,3,3] (.node 593 148 [2,2,37] (.node 447 148 [2,2,37] .nil .nil) (.node 669 74 [2,37] .nil .nil)) .nil)))) (.node 1009 504 [2,2,2,3,3,7] (.node 783 252 [2,2,3,3,7] .nil (.node 931 126 [2,3,3,7] .nil (.node 969 72 [2,2,2,3,3] .nil (.node 981 36 [2,2,3,3] (.node 491 490 [2,5,7,7] (.node 473 70 [2,5,7] .nil .nil) (.node 899 140 [2,2,5,7] .nil (.node 957 140 [2,2,5,7] .nil .nil))) (.node 999 36 [2,2,3,3] .nil .nil))))) (.node 1137 378 [2,3,3,3,7] .nil (.node 1377 216 [2,2,2,3,3,3] (.node 1293 86 [2,43] .nil .nil) (.node 1429 84 [2,2,3,7] (.node 1195 476 [2,2,7,17] .nil (.node 1227 204 [2,2,3,17] .nil (.node 1233 204 [2,2,3,17] (.node 1173 88 [2,2,2,11] (.node 587 586 [2,293] .nil .nil) (.node 1191 44 [2,2,11] .nil .nil)) (.node 1339 204 [2,2,3,17] .nil (.node 1421 84 [2,2,3,7] .nil .nil))))) (.node 1469 84 [2,2,3,7] .nil (.node 1479 56 [2,2,2,7] .nil (.node 1505 84 [2,2,3,7] (.node 1415 188 [2,2,47] .nil .nil) .nil)))))))) (.node 1541 66 [2,3,11] (.node 1405 140 [2,2,5,7] (.node 1007 468 [2,2,3,3,13] .nil (.node 1249 156 [2,2,3,13] (.node 1099 156 [2,2,3,13] .nil (.node 1113 156 [2,2,3,13] (.node 557 556 [2,2,139] .nil .nil) (.node 1183 156 [2,2,3,13] .nil (.node 1185 156 [2,2,3,13] (.node 1115 148 [2,2,37] .nil .nil) .nil)))) (.node 1387 18 [2,3,3] (.node 1273 198 [2,3,3,11] (.node 963 318 [2,3,53] .nil .nil) (.node 1311 198 [2,3,3,11] (.node 1049 262 [2,131] (.node 789 262 [2,131] .nil .nil) .nil) (.node 1323 126 [2,3,3,7] .nil .nil))) .nil))) .nil) .nil))) .nil) (.node 1081 253 [11,23] (.node 541 540 [2,2,3,3,3,5] (.node 407 180 [2,2,3,3,5] .nil (.node 475 180 [2,2,3,3,5] .nil (.node 495 60 [2,2,3,5] .nil (.node 525 60 [2,2,3,5] .nil (.node 533 60 [2,2,3,5] (.node 457 76 [2,2,19] (.node 455 12 [2,2,3] .nil .nil) .nil) .nil))))) (.node 811 270 [2,3,3,3,5] (.node 803 90 [2,3,3,5] .nil .nil) (.node 813 270 [2,3,3,3,5] .nil (.node 891 270 [2,3,3,3,5] .nil (.node 905 180 [2,2,3,3,5] (.node 681 226 [2,113] .nil .nil) (.node 925 180 [2,2,3,3,5] (.node 667 308 [2,2,7,11] (.node 657 18 [2,3,3] .nil .nil) (.node 805 132 [2,2,3,11] .nil (.node 871 132 [2,2,3,11] (.node 649 290 [2,5,29] (.node 489 162 [2,3,3,3,3] .nil (.node 629 72 [2,2,2,3,3] .nil .nil)) .nil) (.node 897 132 [2,2,3,11] .nil (.node 903 42 [2,3,7] .nil .nil))))) (.node 1037 120 [2,2,2,3,5] .nil (.node 1045 180 [2,2,3,3,5] (.node 523 522 [2,3,3,29] (.node 413 174 [2,3,29] .nil (.node 513 18 [2,3,3] .nil .nil)) (.node 767 348 [2,2,3,29] .nil .nil)) (.node 1053 108 [2,2,3,3,3] .nil (.node 1071 24 [2,2,2,3] .nil .nil)))))))))) (.node 601 25 [5,5] (.node 401 200 [2,2,2,5,5] (.node 303 100 [2,2,5,5] .nil (.node 375 100 [2,2,5,5] .nil .nil)) (.node 505 100 [2,2,5,5] (.node 433 72 [2,2,2,3,3] (.node 405 108 [2,2,3,3,3] .nil .nil) (.node 459 72 [2,2,2,3,3] .nil (.node 481 36 [2,2,3,3] (.node 427 60 [2,2,3,5] .nil (.node 429 60 [2,2,3,5] .nil (.node 453 30 [2,3,5] (.node 227 226 [2,113] .nil .nil) (.node 465 20 [2,2,5] .nil .nil)))) (.node 493 56 [2,2,2,7] (.node 415 164 [2,2,41] (.node 399 18 [2,3,3] .nil .nil) .nil) .nil)))) (.node 549 60 [2,2,3,5] .nil (.node 561 40 [2,2,2,5] (.node 527 40 [2,2,2,5] .nil .nil) (.node 595 24 [2,2,2,3] (.node 437 198 [2,3,3,11] .nil (.node 567 54 [2,3,3,3] .nil .nil)) .nil))))) (.node 2089 29 [29] (.node 1569 522 [2,3,3,29] (.node 1347 224 [2,2,2,2,2,7] .nil .nil) (.node 1593 522 [2,3,3,29] (.node 797 796 [2,2,199] .nil .nil) (.node 1745 348 [2,2,3,29] .nil (.node 2065 348 [2,2,3,29] (.node 1557 516 [2,2,3,43] .nil (.node 2037 48 [2,2,2,2,3] (.node 1019 1018 [2,509] .nil .nil) .nil)) (.node 2071 36 [2,2,3,3] (.node 1529 690 [2,3,5,23] (.node 1149 382 [2,191] .nil .nil) .nil) .nil))))) (.node 937 117 [3,3,13] (.node 845 156 [2,2,3,13] .nil (.node 901 104 [2,2,2,13] (.node 707 300 [2,2,3,5,5] .nil (.node 779 180 [2,2,3,3,5] .nil (.node 837 90 [2,3,3,5] (.node 419 418 [2,11,19] .nil .nil) (.node 861 60 [2,2,3,5] .nil (.node 875 300 [2,2,3,5,5] .nil .nil))))) .nil)) (.node 1393 99 [3,3,11] (.node 929 464 [2,2,2,2,29] (.node 885 116 [2,2,29] (.node 443 442 [2,13,17] .nil .nil) .nil) (.node 1047 348 [2,2,3,29] .nil (.node 1239 174 [2,3,29] .nil .nil))) (.node 1783 891 [3,3,3,3,11] (.node 1691 198 [2,3,3,11] .nil (.node 1701 162 [2,3,3,3,3] (.node 1507 340 [2,2,5,17] .nil .nil) .nil)) (.node 89 11 [11] (.node 69 22 [2,11] .nil (.node 85 8 [2,2,2] .nil .nil)) (.node 1231 615 [3,5,41] (.node 913 410 [2,5,41] (.node 873 48 [2,2,2,2,3] .nil .nil) .nil) (.node 161 33 [3,11] (.node 155 20 [2,2,5] .nil .nil) (.node 1433 179 [179] (.node 1077 358 [2,179] .nil .nil) (.node 7 3 [3] .nil (.node 127 7 [7] .nil (.node 343 147 [3,7,7] .nil (.node 497 105 [3,5,7] .nil (.node 727 121 [11,11] .nil (.node 919 153 [3,3,17] .nil (.node 1151 575 [5,5,23] .nil (.node 1367 683 [683] .nil (.node 1543 771 [3,257] .nil (.node 1817 429 [3,11,13] .nil .nil)))))))))))))))))))))

private def forest7 : CertForest :=
  (.node 15721 1287 [3,3,11,13] (.node 13105 2620 [2,2,5,131] (.node 8737 4368 [2,2,2,2,3,7,13] (.node 7651 1092 [2,2,3,7,13] (.node 6121 1530 [2,3,3,5,17] (.node 5833 306 [2,3,3,17] (.node 5705 324 [2,2,3,3,3,3] (.node 4281 1426 [2,23,31] (.node 2141 2140 [2,2,5,107] (.node 1929 214 [2,107] .nil .nil) .nil) (.node 5581 124 [2,2,31] (.node 5475 180 [2,2,3,3,5] (.node 5461 14 [2,7] (.node 4901 1092 [2,2,3,7,13] (.node 4785 140 [2,2,5,7] (.node 4709 184 [2,2,2,23] (.node 4285 428 [2,2,107] (.node 3811 612 [2,2,3,3,17] (.node 3049 762 [2,3,127] (.node 2545 508 [2,2,127] (.node 1697 848 [2,2,2,2,53] (.node 1605 212 [2,2,53] .nil .nil) .nil) .nil) .nil) (.node 3973 476 [2,2,7,17] (.node 1987 1986 [2,3,331] .nil .nil) .nil)) .nil) .nil) .nil) (.node 5371 260 [2,2,5,13] (.node 3949 1790 [2,5,179] (.node 2633 1316 [2,2,7,47] (.node 1977 658 [2,7,47] .nil .nil) (.node 3913 84 [2,2,3,7] (.node 2609 1304 [2,2,2,163] (.node 1959 652 [2,2,163] .nil .nil) (.node 3265 652 [2,2,163] (.node 3061 204 [2,2,3,17] (.node 1531 1530 [2,3,3,5,17] (.node 1133 510 [2,3,5,17] .nil (.node 1463 90 [2,3,3,5] .nil .nil)) (.node 2863 204 [2,2,3,17] (.node 2033 954 [2,3,3,53] (.node 1527 508 [2,2,127] .nil .nil) .nil) .nil)) (.node 3205 64 [2,2,2,2,2,2] (.node 2137 1068 [2,2,3,89] (.node 1611 534 [2,3,89] (.node 1551 230 [2,5,23] .nil .nil) .nil) .nil) .nil)) .nil)) .nil)) .nil) .nil)) .nil) .nil) .nil)) .nil) .nil) .nil) .nil) .nil) .nil) (.node 111961 9231 [3,17,181] (.node 93325 18660 [2,2,3,5,311] (.node 91417 2828 [2,2,7,101] (.node 84393 7032 [2,2,2,3,293] (.node 42197 42196 [2,2,7,11,137] (.node 38365 3836 [2,2,7,137] (.node 19321 19182 [2,3,23,139] (.node 16561 2760 [2,2,2,3,5,23] (.node 15181 1656 [2,2,2,3,3,23] (.node 13225 5060 [2,2,5,11,23] (.node 13039 696 [2,2,2,3,29] (.node 8881 4346 [2,41,53] (.node 6661 2220 [2,2,3,5,37] (.node 4441 2220 [2,2,3,5,37] (.node 2221 2220 [2,2,3,5,37] (.node 1639 740 [2,2,5,37] (.node 1501 234 [2,3,3,13] (.node 1201 300 [2,2,3,5,5] (.node 909 300 [2,2,3,5,5] .nil (.node 1067 240 [2,2,2,2,3,5] .nil (.node 1111 100 [2,2,5,5] .nil (.node 1125 300 [2,2,3,5,5] (.node 563 562 [2,281] .nil .nil) (.node 1155 60 [2,2,3,5] .nil .nil))))) (.node 1313 300 [2,2,3,5,5] (.node 1245 164 [2,2,41] .nil .nil) .nil)) .nil) (.node 1937 444 [2,2,3,37] .nil .nil)) .nil) (.node 5513 1332 [2,2,3,3,37] (.node 2809 2756 [2,2,13,53] (.node 1873 936 [2,2,2,3,3,13] (.node 1431 468 [2,2,3,3,13] .nil (.node 1731 144 [2,2,2,2,3,3] .nil (.node 1843 144 [2,2,2,2,3,3] .nil (.node 1853 72 [2,2,2,3,3] .nil (.node 1855 156 [2,2,3,13] .nil .nil))))) .nil) .nil) (.node 6649 180 [2,2,3,3,5] (.node 5545 1108 [2,2,277] (.node 3697 1848 [2,2,2,3,7,11] (.node 3573 132 [2,2,3,11] (.node 1787 1786 [2,19,47] .nil .nil) .nil) .nil) .nil) .nil))) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) (.node 225721 2565 [3,3,3,5,19] (.node 223777 2052 [2,2,3,3,3,19] (.node 223561 3108 [2,2,3,7,37] (.node 204985 37260 [2,2,3,3,3,3,5,23] (.node 201241 3796 [2,2,13,73] (.node 134161 67080 [2,2,2,3,5,13,43] (.node 100621 33540 [2,2,3,5,13,43] (.node 99541 2340 [2,2,3,3,5,13] (.node 66361 33180 [2,2,3,5,7,79] (.node 64351 6636 [2,2,3,7,79] (.node 57247 12870 [2,3,3,5,11,13] (.node 38881 19082 [2,7,29,47] (.node 37441 1440 [2,2,2,2,2,3,3,5] (.node 37297 180 [2,2,3,3,5] (.node 36505 3108 [2,2,3,7,37] (.node 35881 676 [2,2,13,13] (.node 35497 1380 [2,2,3,5,23] (.node 17749 17748 [2,2,3,3,17,29] (.node 11833 5916 [2,2,3,17,29] (.node 9865 1972 [2,2,17,29] (.node 4933 4932 [2,2,3,3,137] (.node 4921 36 [2,2,3,3] (.node 4105 820 [2,2,5,41] (.node 2053 2052 [2,2,3,3,3,19] (.node 1805 684 [2,2,3,3,19] .nil .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) (.node 463 231 [3,7,11] (.node 441 42 [2,3,7] (.node 353 88 [2,2,2,11] (.node 345 44 [2,2,11] (.node 173 172 [2,2,43] .nil .nil) .nil) (.node 363 110 [2,5,11] .nil (.node 391 88 [2,2,2,11] .nil (.node 397 44 [2,2,11] (.node 299 132 [2,2,3,11] .nil (.node 335 132 [2,2,3,11] .nil (.node 365 36 [2,2,3,3] (.node 339 28 [2,2,7] .nil .nil) .nil))) (.node 425 40 [2,2,2,5] (.node 321 106 [2,53] .nil .nil) .nil))))) .nil) (.node 337 21 [3,7] (.node 261 84 [2,2,3,7] (.node 131 130 [2,5,13] .nil .nil) (.node 291 48 [2,2,2,2,3] .nil (.node 301 42 [2,3,7] (.node 251 50 [2,5,5] .nil (.node 279 30 [2,3,5] .nil (.node 287 60 [2,2,3,5] (.node 267 22 [2,11] .nil .nil) .nil))) .nil))) (.node 217 15 [3,5] (.node 185 36 [2,2,3,3] (.node 141 46 [2,23] (.node 113 28 [2,2,7] (.node 87 28 [2,2,7] .nil .nil) (.node 123 20 [2,2,5] .nil (.node 129 14 [2,7] .nil .nil))) .nil) .nil) (.node 7217 1545 [3,5,103] (.node 5413 1804 [2,2,11,41] (.node 2707 2706 [2,3,11,41] (.node 1909 902 [2,11,41] (.node 1391 636 [2,2,3,53] .nil .nil) .nil) .nil) .nil) (.node 553 39 [3,13] (.node 417 138 [2,3,23] .nil (.node 423 138 [2,3,23] .nil .nil)) (.node 2311 1155 [3,5,7,11] (.node 2077 330 [2,3,5,11] (.node 1735 692 [2,2,173] .nil .nil) .nil) (.node 199 99 [3,3,11] (.node 189 18 [2,3,3] .nil .nil) (.node 1471 245 [5,7,7] (.node 1419 70 [2,5,7] .nil .nil) (.node 23 11 [11] .nil (.node 151 15 [3,5] .nil (.node 359 179 [179] .nil (.node 503 251 [251] .nil (.node 743 371 [7,53] .nil (.node 967 483 [3,7,23] .nil (.node 1223 611 [13,47] .nil (.node 1399 233 [233] .nil (.node 1559 779 [19,41] .nil (.node 1823 911 [911] .nil .nil)))))))))))))))))))))


private lemma hforest0 : checkForest 0 forest0 = true := by decide +kernel
private lemma hforest1 : checkForest 0 forest1 = true := by decide +kernel
private lemma hforest2 : checkForest 0 forest2 = true := by decide +kernel
private lemma hforest3 : checkForest 0 forest3 = true := by decide +kernel
private lemma hforest4 : checkForest 0 forest4 = true := by decide +kernel
private lemma hforest5 : checkForest 0 forest5 = true := by decide +kernel
private lemma hforest6 : checkForest 0 forest6 = true := by decide +kernel
private lemma hforest7 : checkForest 0 forest7 = true := by decide +kernel

private def allCollected : List ℕ :=
  collectSmall forest7 (collectSmall forest6 (collectSmall forest5 (collectSmall forest4 (collectSmall forest3 (collectSmall forest2 (collectSmall forest1 (collectSmall forest0 ([]))))))))

private lemma hallOdds : checkOdds 999 3 (sortSmall allCollected) = true := by
  decide +kernel

private lemma allCollected_term : ∀ x ∈ allCollected, ∃ n, Even (OMA.S_oeis_a306833.next^[n] x) := by
  have h0 : ∀ x ∈ collectSmall forest0 [], ∃ n, Even (OMA.S_oeis_a306833.next^[n] x) :=
    checkForest_spec forest0 0 [] hforest0 (Or.inl rfl) (fun _ h => by cases h)
  have h1 := checkForest_spec forest1 0 _ hforest1 (Or.inl rfl) h0
  have h2 := checkForest_spec forest2 0 _ hforest2 (Or.inl rfl) h1
  have h3 := checkForest_spec forest3 0 _ hforest3 (Or.inl rfl) h2
  have h4 := checkForest_spec forest4 0 _ hforest4 (Or.inl rfl) h3
  have h5 := checkForest_spec forest5 0 _ hforest5 (Or.inl rfl) h4
  have h6 := checkForest_spec forest6 0 _ hforest6 (Or.inl rfl) h5
  exact checkForest_spec forest7 0 _ hforest7 (Or.inl rfl) h6

private lemma next_one : OMA.S_oeis_a306833.next 1 = 2 := by
  unfold OMA.S_oeis_a306833.next
  rw [dif_pos odd_one, Nat.find_eq_iff]
  refine ⟨⟨by omega, by simp [Nat.ModEq]⟩, ?_⟩
  intro j hj ⟨h1, _⟩
  omega

end OMA.R_oeis_a306833_R2_Proof

theorem OMA.solution : OMA.R_oeis_a306833_R2.H1 := by
  intro c hc
  by_cases he : Even c
  · exact ⟨0, by simpa using he⟩
  · by_cases h1 : c = 1
    · subst h1
      exact ⟨1, by simp [OMA.R_oeis_a306833_R2_Proof.next_one]⟩
    · have hodd : c % 2 = 1 := by
        have := (Nat.even_iff.not).mp he
        omega
      have hc3 : 3 ≤ c := by omega
      have hi : (c - 3) / 2 < 999 := by omega
      have hmem1 := OMA.R_oeis_a306833_R2_Proof.checkOdds_spec 999 3
        (OMA.R_oeis_a306833_R2_Proof.sortSmall OMA.R_oeis_a306833_R2_Proof.allCollected)
        OMA.R_oeis_a306833_R2_Proof.hallOdds ((c - 3) / 2) hi
      have hceq : 3 + 2 * ((c - 3) / 2) = c := by omega
      rw [hceq] at hmem1
      have hmem2 := OMA.R_oeis_a306833_R2_Proof.mem_sortSmall hmem1
      exact OMA.R_oeis_a306833_R2_Proof.allCollected_term c hmem2
