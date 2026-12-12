import OMAStatements.S_mo_140413

/-!
# Partitioning the projective plane

Weak octahedrality allows a consistent choice of signs outside the case where
the set is contained in finitely many projective lines. Taking double duals
gives closed acute convex cones that cover up to sign.

If two cells had overlapping interiors, the other two would have to cover
every orthogonal plane in an open family. Their same-sign and opposite-sign
contacts are orthogonal, so one family of contacts lies in a fixed line.
This rules out such an open family and also forces every cell to have interior.

For any cell, at most one orientation of each other cell has contact of
dimension two. Separation therefore gives three halfspaces. Acuteness makes
their coordinate map injective, and Gram–Schmidt on the three resulting rays
places the cell in a closed orthant.
-/

open scoped LinearAlgebra.Projectivization RealInnerProductSpace
open Set Filter

namespace OMA.ProjectivePartition

open OMA.S_mo_140413

private theorem inner_symm (x y : V) : ⟪x, y⟫ = ⟪y, x⟫ :=
  real_inner_comm _ _

private def Rep (S : Set (ℙ ℝ V)) (x : V) : Prop :=
  ∃ hx : x ≠ 0, Projectivization.mk ℝ x hx ∈ S

private theorem rep_neg_iff {S : Set (ℙ ℝ V)} {x : V} : Rep S (-x) ↔ Rep S x := by
  classical
  have step : ∀ v : V, Rep S v → Rep S (-v) := by
    intro v ⟨hv, hS⟩
    refine ⟨neg_ne_zero.mpr hv, ?_⟩
    have heq := (Projectivization.mk_eq_mk_iff ℝ (-v) v (neg_ne_zero.mpr hv) hv).2
      ⟨-1, neg_one_smul ℝ v⟩
    rwa [heq]
  exact ⟨fun h => by simpa only [neg_neg] using step (-x) h, step x⟩

private theorem coord_inner (e : OrthonormalBasis (Fin 3) ℝ V) (x y : V) :
    ⟪x, y⟫ = ∑ i, ⟪e i, x⟫ * ⟪e i, y⟫ := by
  calc
    ⟪x, y⟫ = ⟪∑ i, (e.repr x).ofLp i • e i, y⟫ :=
      congrArg (fun v => ⟪v, y⟫) (e.sum_repr x).symm
    _ = _ := by
      simp only [sum_inner, real_inner_smul_left, e.repr_apply_apply]

private theorem scaled_triple (u w : V) (a : ℝ) :
    0 ≤ ⟪u, a • u⟫ * ⟪u, w⟫ * ⟪a • u, w⟫ := by
  rw [real_inner_smul_right, real_inner_smul_left]
  calc
    0 ≤ a ^ 2 * ⟪u, u⟫ * ⟪u, w⟫ ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg a) real_inner_self_nonneg) (sq_nonneg _)
    _ = _ := by ring

private theorem weak_sign {S : Set (ℙ ℝ V)} (hs : IsWeaklyOctahedral S)
    {x y z : V} (hx : Rep S x) (hy : Rep S y) (hz : Rep S z) :
    0 ≤ ⟪x, y⟫ * ⟪x, z⟫ * ⟪y, z⟫ := by
  classical
  obtain ⟨hx, hxS⟩ := hx
  obtain ⟨hy, hyS⟩ := hy
  obtain ⟨hz, hzS⟩ := hz
  let a := Projectivization.mk ℝ x hx
  let b := Projectivization.mk ℝ y hy
  let c := Projectivization.mk ℝ z hz
  by_cases hab : a = b
  · obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff ℝ y x hy hx).1 hab.symm
    rw [← hr]
    exact scaled_triple x z r
  by_cases hac : a = c
  · obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff ℝ z x hz hx).1 hac.symm
    rw [← hr, inner_symm y (r • x), mul_comm ⟪x, y⟫]
    exact scaled_triple x y r
  by_cases hbc : b = c
  · obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff ℝ z y hz hy).1 hbc.symm
    rw [← hr, inner_symm x y, inner_symm x (r • y)]
    convert scaled_triple y x (r : ℝ) using 1
    simp only [Units.smul_def]
    ring
  let T : Set (ℙ ℝ V) := {a, b, c}
  have hTS : T ⊆ S := by
    intro l hl
    change l ∈ ({a, b, c} : Set _) at hl
    simp only [mem_insert_iff, mem_singleton_iff] at hl
    rcases hl with rfl | rfl | rfl
    exacts [hxS, hyS, hzS]
  have hcard : T.ncard = 3 := by
    change ({a, b, c} : Set _).ncard = 3
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]),
      Set.ncard_insert_of_notMem (by simp [hbc]), Set.ncard_singleton]
  obtain ⟨e, he⟩ := hs T hTS hcard
  have lift (v : V) (hv : v ≠ 0) (hm : Projectivization.mk ℝ v hv ∈ T) :
      ∃ (w : V) (t : ℝ), t • w = v ∧ ∀ i, 0 ≤ ⟪e i, w⟫ := by
    obtain ⟨w, hw, h, hpos⟩ := he _ hm
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff ℝ v w hv hw).1 h.symm
    exact ⟨w, t, ht, hpos⟩
  obtain ⟨u, r, hxu, hu⟩ := lift x hx (by change a ∈ T; simp [T])
  obtain ⟨v, s, hyv, hv⟩ := lift y hy (by change b ∈ T; simp [T])
  obtain ⟨w, t, hzw, hw⟩ := lift z hz (by change c ∈ T; simp [T])
  have nonneg (p q : V) (hp : ∀ i, 0 ≤ ⟪e i, p⟫) (hq : ∀ i, 0 ≤ ⟪e i, q⟫) :
      0 ≤ ⟪p, q⟫ := by
    rw [coord_inner e]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hq i))
  rw [← hxu, ← hyv, ← hzw]
  simp only [real_inner_smul_left, real_inner_smul_right]
  calc
    0 ≤ (r * s * t) ^ 2 * (⟪u, v⟫ * ⟪u, w⟫ * ⟪v, w⟫) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (nonneg u v hu hv)
        (nonneg u w hu hw)) (nonneg v w hv hw))
    _ = _ := by ring

private def Large (S : Set (ℙ ℝ V)) : Prop :=
  ∀ F : Finset V, (∀ v ∈ F, v ≠ 0) → ∃ w, Rep S w ∧ ∀ v ∈ F, ⟪v, w⟫ ≠ 0

private def Acute (K : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∈ K → y ∈ K → 0 ≤ ⟪x, y⟫

private theorem oriented {S : Set (ℙ ℝ V)} (hs : IsWeaklyOctahedral S) (hl : Large S) :
    ∃ A : Set V, Acute A ∧ ∀ x, Rep S x → x ∈ A ∨ -x ∈ A := by
  classical
  obtain ⟨r, hr, _⟩ := hl ∅ (by simp)
  let P : Set V := {x | Rep S x ∧ 0 < ⟪r, x⟫}
  have hP : Acute P := by
    intro x y hx hy
    have h := weak_sign hs hr hx.1 hy.1
    exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using h) (mul_pos hx.2 hy.2)
  have generic (F : Finset V) (hn : ∀ v ∈ F, v ≠ 0) :
      ∃ w ∈ P, ∀ v ∈ F, ⟪v, w⟫ ≠ 0 := by
    obtain ⟨w, hw, h⟩ := hl (insert r F) (by
      intro v hv
      rcases Finset.mem_insert.mp hv with he | hm
      · exact he ▸ hr.choose
      · exact hn v hm)
    have hwr := h r (by simp)
    have hF (v : V) (hv : v ∈ F) := h v (Finset.mem_insert_of_mem hv)
    rcases lt_or_gt_of_ne hwr with hn | hp
    · exact ⟨-w, ⟨rep_neg_iff.mpr hw, by simpa using hn⟩, fun v hv => by
        simpa only [inner_neg_right, neg_ne_zero] using hF v hv⟩
    · exact ⟨w, ⟨hw, hp⟩, hF⟩
  let A : Set V := {x | Rep S x ∧ ∀ y ∈ P, 0 ≤ ⟪y, x⟫}
  refine ⟨A, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨w, hw, hg⟩ := generic {x, y} (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      exacts [hx.1.choose, hy.1.choose])
    have hposx : 0 < ⟪w, x⟫ := lt_of_le_of_ne (hx.2 w hw) (by
      rw [inner_symm w x]; exact Ne.symm (hg x (by simp)))
    have hposy : 0 < ⟪w, y⟫ := lt_of_le_of_ne (hy.2 w hw) (by
      rw [inner_symm w y]; exact Ne.symm (hg y (by simp)))
    have h := weak_sign hs hw.1 hx.1 hy.1
    exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using h) (mul_pos hposx hposy)
  · intro x hx
    by_cases hall : ∀ y ∈ P, 0 ≤ ⟪y, x⟫
    · exact Or.inl ⟨hx, hall⟩
    push Not at hall
    obtain ⟨v, hv, hneg⟩ := hall
    refine Or.inr ⟨rep_neg_iff.mpr hx, ?_⟩
    intro u hu
    rw [inner_neg_right, neg_nonneg]
    by_contra! hup
    obtain ⟨w, hw, hg⟩ := generic {u, v, x} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [hu.1.choose, hv.1.choose, hx.choose])
    have hu' : 0 < ⟪u, w⟫ := lt_of_le_of_ne (hP hu hw) (Ne.symm (hg u (by simp)))
    have hv' : 0 < ⟪v, w⟫ := lt_of_le_of_ne (hP hv hw) (Ne.symm (hg v (by simp)))
    have h₁ := weak_sign hs hu.1 hw.1 hx
    have h₂ := weak_sign hs hv.1 hw.1 hx
    have hp : 0 ≤ ⟪w, x⟫ := nonneg_of_mul_nonneg_right (by simpa [mul_comm] using h₁)
      (mul_pos hu' hup)
    have hn : ⟪w, x⟫ ≤ 0 := nonpos_of_mul_nonneg_right (by simpa [mul_comm] using h₂)
      (mul_neg_of_pos_of_neg hv' hneg)
    exact hg x (by simp) (by rw [← inner_symm w x]; exact le_antisymm hn hp)

private def negSet (A : Set V) : Set V := {x | -x ∈ A}

private def bothSigns (A : Set V) : Set V := A ∪ negSet A

private theorem closed_negSet {A : Set V} (h : IsClosed A) : IsClosed (negSet A) :=
  h.preimage continuous_neg

private theorem closed_bothSigns {A : Set V} (h : IsClosed A) : IsClosed (bothSigns A) :=
  h.union (closed_negSet h)

private theorem acute_negSet {A : Set V} (h : Acute A) : Acute (negSet A) := by
  intro x y hx hy
  simpa only [inner_neg_left, inner_neg_right, neg_neg] using h hx hy

private theorem no_antipodes {A : Set V} (h : Acute A) {x : V}
    (hx : x ∈ A) (hn : -x ∈ A) : x = 0 := by
  have h₁ := h hx hn
  rw [inner_neg_right, neg_nonneg] at h₁
  exact inner_self_eq_zero.mp (le_antisymm h₁ real_inner_self_nonneg)

private def dual (A : Set V) : Set V := {x | ∀ y ∈ A, 0 ≤ ⟪y, x⟫}

private theorem closed_dual (A : Set V) : IsClosed (dual A) := by
  have h : dual A = ⋂ (y : V) (_ : y ∈ A), {x | 0 ≤ ⟪y, x⟫} := by
    ext x
    simp [dual]
  rw [h]
  exact isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_const.inner continuous_id)

private def cone_dual (A : Set V) : ConvexCone ℝ V where
  carrier := dual A
  smul_mem' t ht x hx y hy := by
    rw [real_inner_smul_right]
    exact mul_nonneg ht.le (hx y hy)
  add_mem' x hx z hz y hy := by
    rw [inner_add_right]
    exact add_nonneg (hx y hy) (hz y hy)

private theorem subset_double_dual (A : Set V) : A ⊆ dual (dual A) := by
  intro x hx y hy
  rw [inner_symm y x]
  exact hy x hx

private theorem acute_double_dual {A : Set V} (h : Acute A) : Acute (dual (dual A)) := by
  intro x y hx hy
  apply hy x
  intro z hz
  exact hx z (fun w hw => h hw hz)

/-- A closed set contains the limit of every positive perturbation of the given form. -/
private theorem closed_of_perturb {K : Set V} (hK : IsClosed K) {x u : V}
    (h : ∀ t : ℝ, 0 < t → x + t • u ∈ K) : x ∈ K := by
  obtain ⟨t, _, ht, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hc : Continuous (fun a : ℝ => x + a • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hl := hc.continuousAt.tendsto.comp hlim
  simpa only [Function.comp_def, zero_smul, add_zero] using
    hK.mem_of_tendsto hl (Eventually.of_forall fun n => h (t n) (ht n))

private theorem interior_inner_pos {K : Set V} (hK : Acute K) {x y : V}
    (hx : x ∈ interior K) (hy : y ∈ K) (hne : y ≠ 0) : 0 < ⟪x, y⟫ := by
  have h0 := hK (interior_subset hx) hy
  by_contra! h
  have hz := le_antisymm h h0
  have hx' : x ∈ (interior K)ᶜ := by
    apply closed_of_perturb isOpen_interior.isClosed_compl (u := -y)
    intro t ht hxt
    have hh := hK (interior_subset hxt) hy
    rw [inner_add_left, real_inner_smul_left, inner_neg_left, hz, zero_add] at hh
    have hp : 0 < ⟪y, y⟫ := real_inner_self_pos.mpr hne
    linarith [mul_neg_of_pos_of_neg ht (neg_neg_of_pos hp)]
  exact hx' hx

private theorem submodule_empty_interior (P : Submodule ℝ V) (hP : P ≠ ⊤) :
    interior (P : Set V) = ∅ := by
  obtain ⟨u, hu⟩ : ∃ u : V, u ∉ P := by
    by_contra! hn
    exact hP (Submodule.eq_top_iff'.2 hn)
  apply Set.eq_empty_iff_forall_notMem.2
  intro x hx
  have hm : x ∈ P := interior_subset hx
  have hn : x ∈ (interior (P : Set V))ᶜ := by
    apply closed_of_perturb isOpen_interior.isClosed_compl (u := u)
    intro t ht hxt
    have htu := P.sub_mem (interior_subset hxt) hm
    rw [add_sub_cancel_left] at htu
    exact hu ((Submodule.smul_mem_iff _ ht.ne').1 htu)
  exact hn hx

private theorem avoid_finite {ι : Type*} (I : Finset ι) (F : ι → Set V)
    (hc : ∀ j ∈ I, IsClosed (F j)) (he : ∀ j ∈ I, interior (F j) = ∅)
    {U : Set V} (hU : IsOpen U) (hn : U.Nonempty) :
    ∃ x ∈ U, ∀ j ∈ I, x ∉ F j := by
  classical
  induction I using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨x, hx⟩ := hn
    exact ⟨x, hx, by simp⟩
  | @insert j I hj ih =>
    have hd : (U \ F j).Nonempty := by
      by_contra! hempty
      have hsub : U ⊆ F j := by
        intro x hx
        by_contra hneg
        exact (show (U \ F j).Nonempty from ⟨x, hx, hneg⟩).ne_empty hempty
      have : U ⊆ (∅ : Set V) := by
        rw [← he j (Finset.mem_insert_self _ _)]
        exact interior_maximal hsub hU
      exact hn.ne_empty (Set.subset_empty_iff.mp this)
    obtain ⟨x, hx, ha⟩ := ih
      (fun i hi => hc i (Finset.mem_insert_of_mem hi))
      (fun i hi => he i (Finset.mem_insert_of_mem hi))
      (hU.sdiff (hc j (Finset.mem_insert_self _ _))) hd
    exact ⟨x, hx.1, fun k hk => (Finset.mem_insert.mp hk).elim
      (fun h => h.symm ▸ hx.2) (ha k)⟩

private theorem punctured_plane (W : Submodule ℝ V) (hd : 1 < Module.finrank ℝ W) :
    IsPreconnected {x : V | x ∈ W ∧ x ≠ 0} ∧
      ({x : V | x ∈ W ∧ x ≠ 0} : Set V).Nonempty := by
  have hr : 1 < Module.rank ℝ W := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hd
  have hp := isPathConnected_compl_singleton_of_one_lt_rank hr (0 : W)
  have hi := hp.isConnected.image (f := (Subtype.val : W → V)) continuous_subtype_val.continuousOn
  have hEq : (Subtype.val : W → V) '' ({0}ᶜ : Set W) = {x : V | x ∈ W ∧ x ≠ 0} := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.property, fun h => hw (by simpa using (Subtype.ext h : w = 0))⟩
    · rintro ⟨hx, hn⟩
      exact ⟨⟨x, hx⟩, fun h => hn (congrArg Subtype.val (mem_singleton_iff.mp h)), rfl⟩
  rw [hEq] at hi
  exact ⟨hi.isPreconnected, hi.nonempty⟩

private theorem single_cover_impossible {T A : Set V} (hT : IsPreconnected T)
    (ht : T.Nonempty) (hn : 0 ∉ T) (hs : ∀ x ∈ T, -x ∈ T)
    (hc : IsClosed A) (ha : Acute A) : ¬T ⊆ bothSigns A := by
  intro h
  obtain ⟨x, hx⟩ := ht
  have aux : (T ∩ A).Nonempty → False := by
    rintro ⟨y, hy, hyA⟩
    have hyN : -y ∈ negSet A := by simpa [negSet] using hyA
    obtain ⟨z, hz, hzA, hzN⟩ := isPreconnected_closed_iff.mp hT _ _ hc
      (closed_negSet hc) h ⟨y, hy, hyA⟩ ⟨-y, hs y hy, hyN⟩
    exact hn (no_antipodes ha hzA hzN ▸ hz)
  rcases h hx with hA | hN
  · exact aux ⟨x, hx, hA⟩
  · exact aux ⟨-x, hs x hx, hN⟩

private theorem common_on_plane (W : Submodule ℝ V) (hd : 1 < Module.finrank ℝ W)
    {A B : Set V} (hAc : IsClosed A) (hBc : IsClosed B) (hAa : Acute A) (hBa : Acute B)
    (hcover : ∀ x ∈ W, x ≠ 0 → x ∈ bothSigns A ∪ bothSigns B) :
    ∃ u ∈ W, u ≠ 0 ∧ u ∈ A ∧ u ∈ bothSigns B := by
  obtain ⟨hT, ht⟩ := punctured_plane W hd
  let T : Set V := {x | x ∈ W ∧ x ≠ 0}
  have hn : 0 ∉ T := by simp [T]
  have hs : ∀ x ∈ T, -x ∈ T := fun x hx => ⟨W.neg_mem hx.1, neg_ne_zero.mpr hx.2⟩
  have hsub : T ⊆ bothSigns A ∪ bothSigns B := fun x hx => hcover x hx.1 hx.2
  have hA : (T ∩ bothSigns A).Nonempty := by
    by_contra! h
    exact single_cover_impossible hT ht hn hs hBc hBa
      (fun x hx => (hsub hx).resolve_left fun ha => (by simpa [h] using (show x ∈ T ∩ bothSigns A from ⟨hx, ha⟩)))
  have hB : (T ∩ bothSigns B).Nonempty := by
    by_contra! h
    exact single_cover_impossible hT ht hn hs hAc hAa
      (fun x hx => (hsub hx).resolve_right fun hb => (by simpa [h] using (show x ∈ T ∩ bothSigns B from ⟨hx, hb⟩)))
  obtain ⟨u, hu, huA, huB⟩ := isPreconnected_closed_iff.mp hT _ _
    (closed_bothSigns hAc) (closed_bothSigns hBc) hsub hA hB
  rcases huA with ha | ha
  · exact ⟨u, hu.1, hu.2, ha, huB⟩
  · exact ⟨-u, W.neg_mem hu.1, neg_ne_zero.mpr hu.2, ha, huB.elim (fun hb => Or.inr (by simpa [negSet] using hb))
      (fun hb => Or.inl hb)⟩

private theorem exists_orthogonal_in_plane (W : Submodule ℝ V) (hd : 1 < Module.finrank ℝ W)
    {u : V} (hu : u ∈ W) (hne : u ≠ 0) :
    ∃ v ∈ W, v ≠ 0 ∧ ⟪u, v⟫ = 0 := by
  obtain ⟨w, hw, hwn⟩ : ∃ w ∈ W, w ∉ ℝ ∙ u := by
    by_contra! h
    have hle := Submodule.finrank_mono (show W ≤ ℝ ∙ u from h)
    rw [finrank_span_singleton hne] at hle
    omega
  let a : ℝ := ⟪u, w⟫ / ⟪u, u⟫
  refine ⟨w - a • u, W.sub_mem hw (W.smul_mem _ hu), ?_, ?_⟩
  · intro h
    exact hwn (Submodule.mem_span_singleton.2 ⟨a, (sub_eq_zero.mp h).symm⟩)
  · rw [inner_sub_right, real_inner_smul_right]
    have hh : ⟪u, u⟫ ≠ 0 := (real_inner_self_pos.mpr hne).ne'
    rw [show a * ⟪u, u⟫ = ⟪u, w⟫ from div_mul_cancel₀ _ hh, sub_self]

/-- The two projective closed acute sets have common endpoints of opposite sign in the plane. -/
private theorem opposite_contacts (W : Submodule ℝ V) (hd : 1 < Module.finrank ℝ W)
    {A B : Set V} (hAc : IsClosed A) (hBc : IsClosed B) (hAa : Acute A) (hBa : Acute B)
    (hcover : ∀ x ∈ W, x ≠ 0 → x ∈ bothSigns A ∪ bothSigns B) :
    (∃ u ∈ W, u ≠ 0 ∧ u ∈ A ∧ u ∈ B) ∧ (∃ v ∈ W, v ≠ 0 ∧ v ∈ A ∧ -v ∈ B) := by
  obtain ⟨u, huW, hu0, huA, huB⟩ := common_on_plane W hd hAc hBc hAa hBa hcover
  have step {D : Set V} (hDc : IsClosed D) (hDa : Acute D) (huD : u ∈ D)
      (hcov : ∀ x ∈ W, x ≠ 0 → x ∈ bothSigns A ∪ bothSigns D) :
      ∃ v ∈ W, v ≠ 0 ∧ v ∈ A ∧ -v ∈ D := by
    obtain ⟨v, hvW, hv0, huv⟩ := exists_orthogonal_in_plane W hd huW hu0
    have pos_mem (x : V) (hxW : x ∈ W) (hx : 0 < ⟪u, x⟫) : x ∈ A ∪ D := by
      have hne : x ≠ 0 := by rintro rfl; simp at hx
      rcases hcov x hxW hne with hA | hD
      · refine Or.inl (hA.resolve_right ?_)
        intro hn
        have h := hAa huA hn
        rw [inner_neg_right] at h
        linarith
      · refine Or.inr (hD.resolve_right ?_)
        intro hn
        have h := hDa huD hn
        rw [inner_neg_right] at h
        linarith
    have limit (w : V) (hwW : w ∈ W) (huw : ⟪u, w⟫ = 0) : w ∈ A ∪ D := by
      apply closed_of_perturb (hAc.union hDc) (u := u)
      intro a ha
      apply pos_mem _ (W.add_mem hwW (W.smul_mem a huW))
      rw [inner_add_right, real_inner_smul_right, huw, zero_add]
      exact mul_pos ha (real_inner_self_pos.mpr hu0)
    have h₁ := limit v hvW huv
    have h₂ := limit (-v) (W.neg_mem hvW) (by simp [huv])
    rcases h₁ with hvA | hvD <;> rcases h₂ with hnA | hnD
    · exact (hv0 (no_antipodes hAa hvA hnA)).elim
    · exact ⟨v, hvW, hv0, hvA, hnD⟩
    · exact ⟨-v, W.neg_mem hvW, neg_ne_zero.mpr hv0, hnA, by simpa using hvD⟩
    · exact (hv0 (no_antipodes hDa hvD hnD)).elim
  rcases huB with hb | hb
  · exact ⟨⟨u, huW, hu0, huA, hb⟩, step hBc hBa hb hcover⟩
  · refine ⟨?_, ⟨u, huW, hu0, huA, hb⟩⟩
    obtain ⟨v, hvW, hv0, hvA, hvB⟩ := step (closed_negSet hBc) (acute_negSet hBa) hb
      (fun x hx hn => (hcover x hx hn).imp_right (fun h => h.elim
        (fun hx => Or.inr (by simpa [negSet] using hx)) Or.inl))
    exact ⟨v, hvW, hv0, hvA, by simpa [negSet] using hvB⟩

private theorem dimV : Module.finrank ℝ V = 3 := finrank_euclideanSpace_fin

private theorem spans_orthogonal {A B : Set V}
    (h : ∀ x ∈ A, ∀ y ∈ B, ⟪x, y⟫ = 0) :
    Submodule.span ℝ B ≤ (Submodule.span ℝ A)ᗮ := by
  apply Submodule.span_le.mpr
  intro y hy
  refine (Submodule.mem_orthogonal _ _).mpr ?_
  intro x hx
  have hl : Submodule.span ℝ A ≤ (ℝ ∙ y)ᗮ := Submodule.span_le.mpr fun z hz =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h z hz y hy)
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hl hx)

private theorem contact_orthogonal {A B : Set V} (hA : Acute A) (hB : Acute B) :
    Submodule.span ℝ (A ∩ negSet B) ≤ (Submodule.span ℝ (A ∩ B))ᗮ := by
  apply spans_orthogonal
  intro x hx y hy
  have h₁ := hA hx.1 hy.1
  have h₂ := hB hx.2 hy.2
  rw [inner_neg_right] at h₂
  linarith

private theorem rank_one_span {P : Submodule ℝ V} (hP : Module.finrank ℝ P ≤ 1)
    {p : V} (hp : p ∈ P) (hp₀ : p ≠ 0) : ℝ ∙ p = P := by
  have hl : ℝ ∙ p ≤ P := (Submodule.span_singleton_le_iff_mem _ _).2 hp
  apply Submodule.eq_of_le_of_finrank_le hl
  simpa only [finrank_span_singleton hp₀] using hP

private theorem orthogonal_nonempty_open_impossible {P : Submodule ℝ V}
    (hP : Module.finrank ℝ P ≤ 1) {U : Set V} (hU : IsOpen U) (hn : U.Nonempty)
    (h : ∀ x ∈ U, ∃ p ∈ P, p ≠ 0 ∧ ⟪x, p⟫ = 0) : False := by
  obtain ⟨x₀, hx₀⟩ := hn
  obtain ⟨p, hp, hp₀, _⟩ := h x₀ hx₀
  have hpP := rank_one_span hP hp hp₀
  have hsub : U ⊆ ((ℝ ∙ p)ᗮ : Set V) := by
    intro x hx
    obtain ⟨q, hq, hq₀, hxq⟩ := h x hx
    have hqP := rank_one_span hP hq hq₀
    rw [hpP, ← hqP]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hxq
  have hne : (ℝ ∙ p)ᗮ ≠ ⊤ := by
    intro he
    have hpm : p ∈ (ℝ ∙ p)ᗮ := by rw [he]; trivial
    exact hp₀ (inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hpm))
  have hi := interior_maximal hsub hU hx₀
  rw [submodule_empty_interior _ hne] at hi
  exact hi

private theorem two_plane_cover_impossible {A B U : Set V}
    (hAc : IsClosed A) (hBc : IsClosed B) (hAa : Acute A) (hBa : Acute B)
    (hU : IsOpen U) (hn : U.Nonempty)
    (hc : ∀ x ∈ U, ∀ v : V, ⟪x, v⟫ = 0 → v ≠ 0 → v ∈ bothSigns A ∪ bothSigns B) :
    False := by
  let P := Submodule.span ℝ (A ∩ B)
  let Q := Submodule.span ℝ (A ∩ negSet B)
  have hdim := Submodule.finrank_add_finrank_orthogonal P
  rw [dimV] at hdim
  have hle := Submodule.finrank_mono (contact_orthogonal hAa hBa)
  have step (x : V) (hx : x ∈ U) :
      (∃ p ∈ P, p ≠ 0 ∧ ⟪x, p⟫ = 0) ∧ (∃ q ∈ Q, q ≠ 0 ∧ ⟪x, q⟫ = 0) := by
    let W := (ℝ ∙ x)ᗮ
    have hW : 1 < Module.finrank ℝ W := by
      have hh := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x)
      rw [dimV] at hh
      have hspan : Module.finrank ℝ ↥(ℝ ∙ x) ≤ 1 := by
        by_cases hx : x = 0
        · have hb : (ℝ ∙ (0 : V)) = ⊥ := by
            ext y
            simp
          rw [hx, hb, finrank_bot]
          decide
        · simp [finrank_span_singleton hx]
      change 1 < Module.finrank ℝ ↥((ℝ ∙ x)ᗮ)
      omega
    obtain ⟨⟨p, hpW, hp₀, hpA, hpB⟩, ⟨q, hqW, hq₀, hqA, hqB⟩⟩ :=
      opposite_contacts W hW hAc hBc hAa hBa (by
        intro v hv hv₀
        exact hc x hx v (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv) hv₀)
    exact ⟨⟨p, Submodule.subset_span ⟨hpA, hpB⟩, hp₀,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hpW⟩,
      ⟨q, Submodule.subset_span ⟨hqA, hqB⟩, hq₀,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hqW⟩⟩
  have hsmall : Module.finrank ℝ P ≤ 1 ∨ Module.finrank ℝ Q ≤ 1 := by
    change Module.finrank ℝ Q ≤ Module.finrank ℝ Pᗮ at hle
    omega
  exact hsmall.elim
    (fun hp => orthogonal_nonempty_open_impossible hp hU hn fun x hx => (step x hx).1)
    (fun hq => orthogonal_nonempty_open_impossible hq hU hn fun x hx => (step x hx).2)

private theorem bothSigns_negSet (A : Set V) : bothSigns (negSet A) = bothSigns A := by
  ext x
  simp only [bothSigns, negSet, mem_union, mem_ofPred_eq, neg_neg, or_comm]

private theorem excluded_by_interior {A : Set V} (hA : Acute A) {x v : V}
    (hx : x ∈ interior A) (hv : v ≠ 0) (ho : ⟪x, v⟫ = 0) : v ∉ bothSigns A := by
  rintro (h | h)
  · exact (interior_inner_pos hA hx h hv).ne' ho
  · exact (interior_inner_pos hA hx h (neg_ne_zero.mpr hv)).ne' (by simp [ho])

private theorem two_remaining (C : Fin 4 → Set V)
    (hc : ∀ i, IsClosed (C i)) (ha : ∀ i, Acute (C i))
    {i j : Fin 4} (hij : i ≠ j) {U : Set V} (hU : IsOpen U) (hn : U.Nonempty)
    (h : ∀ x ∈ U, ∀ v : V, ⟪x, v⟫ = 0 → v ≠ 0 →
      ∃ k : Fin 4, k ≠ i ∧ k ≠ j ∧ v ∈ bothSigns (C k)) : False := by
  have aux : ∀ i j : Fin 4, i ≠ j → ∃ a b : Fin 4, ∀ k,
      k ≠ i → k ≠ j → k = a ∨ k = b := by decide
  obtain ⟨a, b, hab⟩ := aux i j hij
  apply two_plane_cover_impossible (hc a) (hc b) (ha a) (ha b) hU hn
  intro x hx v ho hv
  obtain ⟨k, hki, hkj, hk⟩ := h x hx v ho hv
  rcases hab k hki hkj with rfl | rfl
  exacts [Or.inl hk, Or.inr hk]

private theorem finite_closed_union (C : Fin 4 → Set V) (h : ∀ i, IsClosed (C i))
    (J : Finset (Fin 4)) : IsClosed {x | ∃ i ∈ J, x ∈ C i} := by
  have he : {x | ∃ i ∈ J, x ∈ C i} = ⋃ i ∈ (J : Set (Fin 4)), C i := by
    ext x
    simp
  rw [he]
  exact J.finite_toSet.isClosed_biUnion fun i _ => h i

private theorem empty_interior_neg {A : Set V} (h : interior A = ∅) :
    interior (negSet A) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro x hx
  have ho : IsOpen (negSet (interior (negSet A))) := isOpen_interior.preimage continuous_neg
  have hs : negSet (interior (negSet A)) ⊆ A := by
    intro y hy
    have h' : -y ∈ negSet A := interior_subset hy
    simpa [negSet] using h'
  have hi := interior_maximal hs ho (show -x ∈ negSet (interior (negSet A)) from
    by simpa [negSet] using hx)
  rw [h] at hi
  exact hi

private theorem no_interior_union {A B : Set V} (hAc : IsClosed A) (hBc : IsClosed B)
    (hAe : interior A = ∅) (hBe : interior B = ∅) : interior (A ∪ B) = ∅ := by
  classical
  let F : Bool → Set V := fun i => if i then A else B
  have hc : ∀ j : Bool, IsClosed (F j) := by intro j; cases j <;> simpa [F]
  have he : ∀ j : Bool, interior (F j) = ∅ := by intro j; cases j <;> simpa [F]
  apply Set.eq_empty_iff_forall_notMem.2
  intro x hx
  obtain ⟨y, hy, hn⟩ := avoid_finite Finset.univ F (fun j _ => hc j)
    (fun j _ => he j) isOpen_interior ⟨x, hx⟩
  exact (interior_subset hy).elim
    (fun h => hn true (by simp) (by simpa [F] using h))
    (fun h => hn false (by simp) (by simpa [F] using h))

private theorem no_interior_both {A : Set V} (hAc : IsClosed A) (hAe : interior A = ∅) :
    interior (bothSigns A) = ∅ :=
  no_interior_union hAc (closed_negSet hAc) hAe (empty_interior_neg hAe)

private theorem each_interior (C : Fin 4 → Set V)
    (hc : ∀ i, IsClosed (C i)) (ha : ∀ i, Acute (C i))
    (hcover : ∀ v : V, ∃ i, v ∈ bothSigns (C i)) :
    ∀ i, (interior (C i)).Nonempty := by
  classical
  intro i
  by_contra! he
  let J := Finset.univ.erase i
  let D : Set V := {x | ∃ j ∈ J, x ∈ bothSigns (C j)}
  have hd : IsClosed D := finite_closed_union (fun j => bothSigns (C j))
    (fun j => closed_bothSigns (hc j)) J
  have hD : ∀ x : V, x ∈ D := by
    intro x
    by_contra hx
    have ho : IsOpen (Dᶜ) := hd.isOpen_compl
    have hs : Dᶜ ⊆ bothSigns (C i) := by
      intro y hy
      obtain ⟨j, hj⟩ := hcover y
      by_cases hji : j = i
      · simpa [hji] using hj
      · exact False.elim (hy ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, hj⟩)
    have hh := interior_maximal hs ho hx
    rw [no_interior_both (hc i) he] at hh
    exact hh
  obtain ⟨j, hjJ, hj⟩ : ∃ j ∈ J, (interior (C j)).Nonempty := by
    by_contra! hn
    obtain ⟨x, _, hx⟩ := avoid_finite J (fun j => bothSigns (C j))
      (fun j _ => closed_bothSigns (hc j)) (fun j hj => no_interior_both (hc j) (hn j hj))
      isOpen_univ (⟨0, mem_univ 0⟩ : (univ : Set V).Nonempty)
    obtain ⟨k, hkJ, hk⟩ := hD x
    exact hx k hkJ hk
  have hji : j ≠ i := (Finset.mem_erase.mp hjJ).1
  apply two_remaining C hc ha hji isOpen_interior hj
  intro x hx v ho hv
  obtain ⟨k, hkJ, hk⟩ := hD v
  have hkj : k ≠ j := by
    rintro rfl
    exact excluded_by_interior (ha k) hx hv ho hk
  exact ⟨k, hkj, (Finset.mem_erase.mp hkJ).1, hk⟩

private theorem signed_interiors_disjoint (C : Fin 4 → Set V)
    (hc : ∀ i, IsClosed (C i)) (ha : ∀ i, Acute (C i))
    (hcover : ∀ v : V, ∃ i, v ∈ bothSigns (C i))
    {i j : Fin 4} (hij : i ≠ j) {B : Set V} (hB : Acute B)
    (hSign : bothSigns B = bothSigns (C j)) :
    Disjoint (interior (C i)) (interior B) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  apply Set.eq_empty_iff_forall_notMem.2
  intro x hx
  apply two_remaining C hc ha hij (isOpen_interior.inter isOpen_interior) ⟨x, hx⟩
  intro y hy v ho hv
  obtain ⟨k, hk⟩ := hcover v
  refine ⟨k, ?_, ?_, hk⟩
  · rintro rfl
    exact excluded_by_interior (ha k) hy.1 hv ho hk
  · rintro rfl
    exact excluded_by_interior hB hy.2 hv ho (by rw [hSign]; exact hk)

private theorem convex_negSet {A : Set V} (h : Convex ℝ A) : Convex ℝ (negSet A) := by
  exact h.linear_preimage (-LinearMap.id)

private theorem interior_negSet {A : Set V} : interior (negSet A) = negSet (interior A) := by
  have step (B : Set V) : negSet (interior (negSet B)) ⊆ interior B := by
    apply interior_maximal ?_ (isOpen_interior.preimage continuous_neg)
    intro x hx
    have h : -x ∈ negSet B := interior_subset hx
    simpa [negSet] using h
  apply Set.Subset.antisymm
  · intro x hx
    exact step A (by simpa [negSet] using hx : -x ∈ negSet (interior (negSet A)))
  · have hnn : negSet (negSet A) = A := by ext x; simp [negSet]
    simpa only [hnn] using step (negSet A)

private theorem closure_int {A : Set V} (hc : IsClosed A) (hv : Convex ℝ A)
    (hn : (interior A).Nonempty) : closure (interior A) = A :=
  (hv.closure_interior_eq_closure_of_nonempty_interior hn).trans hc.closure_eq

private theorem interior_disjoint_closed {A B : Set V} (hc : IsClosed B) (hv : Convex ℝ B)
    (hn : (interior B).Nonempty) (hi : Disjoint (interior A) (interior B)) :
    Disjoint (interior A) B := by
  have hsub : interior B ⊆ (interior A)ᶜ := fun z hzA hzB => Set.disjoint_left.mp hi hzB hzA
  have hcl : B ⊆ (interior A)ᶜ := by
    rw [← closure_int hc hv hn]
    exact closure_minimal hsub isOpen_interior.isClosed_compl
  exact Set.disjoint_left.mpr fun z hzA hzB => hcl hzB hzA

private theorem separate_cells {A B : Set V} (hAc : IsClosed A) (hBc : IsClosed B)
    (hAv : Convex ℝ A) (hBv : Convex ℝ B) (hAn : (interior A).Nonempty)
    (hBn : (interior B).Nonempty) (hA0 : 0 ∈ A) (hB0 : 0 ∈ B)
    (hdisj : Disjoint (interior A) (interior B)) :
    ∃ f : V →L[ℝ] ℝ, (∀ x ∈ A, 0 ≤ f x) ∧
      (∀ x ∈ B, f x ≤ 0) ∧ ∀ x ∈ interior A, 0 < f x := by
  obtain ⟨g, t, hA, hB⟩ := geometric_hahn_banach_open hAv.interior isOpen_interior hBv.interior hdisj
  have hA' : A ⊆ {x | g x ≤ t} := by
    rw [← closure_int hAc hAv hAn]
    exact closure_minimal (fun x hx => (hA x hx).le) (isClosed_le g.continuous continuous_const)
  have hB' : B ⊆ {x | t ≤ g x} := by
    rw [← closure_int hBc hBv hBn]
    exact closure_minimal (fun x hx => hB x hx) (isClosed_le continuous_const g.continuous)
  have h0 : t = 0 := le_antisymm (by simpa using hB' hB0) (by simpa using hA' hA0)
  subst t
  exact ⟨-g, fun x hx => neg_nonneg.mpr (hA' hx), fun x hx => neg_nonpos.mpr (hB' hx),
    fun x hx => neg_pos.mpr (hA x hx)⟩

private theorem other_three (i : Fin 4) :
    ∃ j : Fin 3 → Fin 4, (∀ k, i ≠ j k) ∧ ∀ l, l ≠ i → ∃ k, j k = l := by
  fin_cases i
  · exact ⟨![1, 2, 3], by decide, by decide⟩
  · exact ⟨![0, 2, 3], by decide, by decide⟩
  · exact ⟨![0, 1, 3], by decide, by decide⟩
  · exact ⟨![0, 1, 2], by decide, by decide⟩

private theorem small_contact (A B : Set V) (ha : Acute A) (hb : Acute B) :
    Module.finrank ℝ (Submodule.span ℝ (A ∩ B)) ≤ 1 ∨
      Module.finrank ℝ (Submodule.span ℝ (A ∩ negSet B)) ≤ 1 := by
  have hdim := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (A ∩ B))
  rw [dimV] at hdim
  have hle := Submodule.finrank_mono (contact_orthogonal ha hb)
  omega

private theorem span_pair_rank (x y : V) :
    Module.finrank ℝ (Submodule.span ℝ ({x, y} : Set V)) ≤ 2 := by
  classical
  let v : Fin 2 → V := ![x, y]
  have hEq : Set.range v = {x, y} := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [v]
    · intro h
      simp only [mem_insert_iff, mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← hEq]
  have hf := finrank_span_le_card (R := ℝ) (Set.range v)
  rw [Set.toFinset_range] at hf
  exact hf.trans (by simpa using (Finset.card_image_le (f := v) (s := Finset.univ)))

private theorem containing_line {P : Submodule ℝ V} (hP : Module.finrank ℝ P ≤ 1) :
    ∃ p : V, P ≤ ℝ ∙ p := by
  by_cases hbot : P = ⊥
  · exact ⟨0, hbot ▸ bot_le⟩
  obtain ⟨p, hp, hp₀⟩ : ∃ p ∈ P, p ≠ 0 := by
    by_contra! h
    exact hbot (le_antisymm (fun x hx => by simpa using h x hx) bot_le)
  exact ⟨p, (rank_one_span hP hp hp₀).ge⟩

/-- Each of the three other projective cells gives at most one bounding plane. -/
private theorem three_halfspaces (C : Fin 4 → Set V)
    (hc : ∀ i, IsClosed (C i)) (hv : ∀ i, Convex ℝ (C i)) (ha : ∀ i, Acute (C i))
    (h0 : ∀ i, 0 ∈ C i) (hcover : ∀ v : V, ∃ i, v ∈ bothSigns (C i)) (i : Fin 4) :
    ∃ f : Fin 3 → V →L[ℝ] ℝ, ∀ x : V, x ∈ C i ↔ ∀ k, 0 ≤ f k x := by
  classical
  let A := C i
  obtain ⟨j, hj, hjs⟩ := other_three i
  let small (k : Fin 3) := Module.finrank ℝ (Submodule.span ℝ (A ∩ C (j k))) ≤ 1
  let D (k : Fin 3) := if small k then negSet (C (j k)) else C (j k)
  let E (k : Fin 3) := if small k then C (j k) else negSet (C (j k))
  have hcD (k) : IsClosed (D k) := by
    by_cases h : small k
    · simpa [D, h] using closed_negSet (hc (j k))
    · simpa [D, h] using hc (j k)
  have hcE (k) : IsClosed (E k) := by
    by_cases h : small k
    · simpa [E, h] using hc (j k)
    · simpa [E, h] using closed_negSet (hc (j k))
  have hvD (k) : Convex ℝ (D k) := by
    by_cases h : small k
    · simpa [D, h] using convex_negSet (hv (j k))
    · simpa [D, h] using hv (j k)
  have hvE (k) : Convex ℝ (E k) := by
    by_cases h : small k
    · simpa [E, h] using hv (j k)
    · simpa [E, h] using convex_negSet (hv (j k))
  have haD (k) : Acute (D k) := by
    by_cases h : small k
    · simpa [D, h] using acute_negSet (ha (j k))
    · simpa [D, h] using ha (j k)
  have haE (k) : Acute (E k) := by
    by_cases h : small k
    · simpa [E, h] using ha (j k)
    · simpa [E, h] using acute_negSet (ha (j k))
  have h0D (k) : 0 ∈ D k := by
    by_cases h : small k <;> simpa [D, h, negSet] using h0 (j k)
  have hsignD (k) : bothSigns (D k) = bothSigns (C (j k)) := by
    by_cases h : small k <;> simp [D, h, bothSigns_negSet]
  have hsignE (k) : bothSigns (E k) = bothSigns (C (j k)) := by
    by_cases h : small k <;> simp [E, h, bothSigns_negSet]
  have hDE (k) : D k ∪ E k = bothSigns (C (j k)) := by
    by_cases h : small k <;> simp [D, E, h, bothSigns, union_comm]
  have hs (k) : Module.finrank ℝ (Submodule.span ℝ (A ∩ E k)) ≤ 1 := by
    by_cases h : small k
    · rw [show E k = C (j k) by simp [E, h]]
      exact h
    · rw [show E k = negSet (C (j k)) by simp [E, h]]
      exact (small_contact A (C (j k)) (ha i) (ha (j k))).resolve_left h
  have hn := each_interior C hc ha hcover
  have hnneg (k : Fin 4) : (interior (negSet (C k))).Nonempty := by
    obtain ⟨x, hx⟩ := hn k
    refine ⟨-x, ?_⟩
    rw [interior_negSet]
    change - -x ∈ interior (C k)
    simpa using hx
  have hnD (k) : (interior (D k)).Nonempty := by
    by_cases h : small k
    · simpa [D, h] using hnneg (j k)
    · simpa [D, h] using hn (j k)
  have hnE (k) : (interior (E k)).Nonempty := by
    by_cases h : small k
    · simpa [E, h] using hn (j k)
    · simpa [E, h] using hnneg (j k)
  have hdD (k) : Disjoint (interior A) (interior (D k)) :=
    signed_interiors_disjoint C hc ha hcover (hj k) (haD k) (hsignD k)
  have hdE (k) : Disjoint (interior A) (interior (E k)) :=
    signed_interiors_disjoint C hc ha hcover (hj k) (haE k) (hsignE k)
  choose f hfA hfD hfpos using fun k =>
    separate_cells (hc i) (hcD k) (hv i) (hvD k) (hn i) (hnD k) (h0 i) (h0D k) (hdD k)
  refine ⟨f, fun x => ⟨fun hx k => hfA k x hx, ?_⟩⟩
  obtain ⟨z, hz⟩ := hn i
  have hzpos (k : Fin 3) : 0 < f k z := hfpos k z hz
  have hzE (k) : z ∉ E k := fun hm =>
    Set.disjoint_left.mp (interior_disjoint_closed (hcE k) (hvE k) (hnE k) (hdE k)) hz hm
  have strict : ∀ x : V, (∀ k, 0 < f k x) → x ∈ A := by
    intro x hx
    by_contra hxA
    let U : Set V := (⋂ k, {w | 0 < f k w}) \ A
    have hU : IsOpen U := (isOpen_iInter_of_finite fun k =>
      isOpen_lt continuous_const (f k).continuous).sdiff (hc i)
    have hUn : U.Nonempty := ⟨x, mem_iInter.mpr hx, hxA⟩
    choose p hp using fun k => containing_line (hs k)
    let L (k : Fin 3) := Submodule.span ℝ ({z, p k} : Set V)
    have hLne (k) : L k ≠ ⊤ := by
      intro he
      have hb := span_pair_rank z (p k)
      change Module.finrank ℝ (L k) ≤ 2 at hb
      rw [he, finrank_top, dimV] at hb
      omega
    obtain ⟨y, hy, hyL⟩ := avoid_finite (Finset.univ : Finset (Fin 3))
      (fun k => (L k : Set V)) (fun k _ => (L k).closed_of_finiteDimensional)
      (fun k _ => submodule_empty_interior (L k) (hLne k)) hU hUn
    let K : Set V := negSet A ∪ (⋃ k, D k ∪ E k)
    have hKc : IsClosed K := (closed_negSet (hc i)).union (isClosed_iUnion_of_finite
      (fun k => (hcD k).union (hcE k)))
    have hcov : (univ : Set V) ⊆ A ∪ K := by
      intro w _
      obtain ⟨l, hl⟩ := hcover w
      by_cases hli : l = i
      · subst l
        exact hl.elim Or.inl (fun hh => Or.inr (Or.inl hh))
      · obtain ⟨k, rfl⟩ := hjs l hli
        exact Or.inr (Or.inr (mem_iUnion.mpr ⟨k, (hDE k).symm ▸ hl⟩))
    have hsconn : IsPreconnected (segment ℝ z y) :=
      (convex_segment z y).isPreconnected
    obtain ⟨w, hwseg, hwA, hwK⟩ := isPreconnected_closed_iff.mp hsconn A K
      (hc i) hKc (fun _ _ => hcov (mem_univ _))
      ⟨z, left_mem_segment ℝ z y, interior_subset hz⟩
      ⟨y, right_mem_segment ℝ z y, (hcov (mem_univ y)).resolve_left hy.2⟩
    obtain ⟨a, b, ha₀, hb₀, hab, rfl⟩ := hwseg
    have hpos (k : Fin 3) : 0 < f k (a • z + b • y) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hhy : 0 < f k y := mem_iInter.mp hy.1 k
      rcases hb₀.eq_or_lt with hb | hb
      · have ha : a = 1 := by linarith
        simpa [ha, ← hb] using hzpos k
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha₀ (hzpos k).le) (mul_pos hb hhy)
    rcases hwK with hwN | hw
    · have hbad := hfA 0 _ hwN
      rw [map_neg] at hbad
      exact (not_le_of_gt (hpos 0)) (neg_nonneg.mp hbad)
    obtain ⟨k, hk⟩ := mem_iUnion.mp hw
    have hwE : a • z + b • y ∈ E k := hk.resolve_left fun hd =>
      (not_le_of_gt (hpos k)) (hfD k _ hd)
    have hbne : b ≠ 0 := by
      intro hb
      have ha : a = 1 := by linarith
      exact hzE k (by simpa [ha, hb] using hwE)
    have hwL : a • z + b • y ∈ L k := by
      have hwP := hp k (Submodule.subset_span (show a • z + b • y ∈ A ∩ E k from ⟨hwA, hwE⟩))
      exact (Submodule.span_mono (by intro q hq; simp at hq ⊢; exact Or.inr hq)) hwP
    have hzL : z ∈ L k := Submodule.subset_span (by simp)
    have hbL := (L k).sub_mem hwL ((L k).smul_mem a hzL)
    rw [add_sub_cancel_left] at hbL
    exact hyL k (Finset.mem_univ _) ((Submodule.smul_mem_iff _ hbne).mp hbL)
  intro hx
  apply closed_of_perturb (hc i) (u := z)
  intro t ht
  apply strict
  intro k
  rw [map_add, map_smul, smul_eq_mul]
  exact add_pos_of_nonneg_of_pos (hx k) (mul_pos ht (hzpos k))

private noncomputable def unit (v : V) : V := ‖v‖⁻¹ • v

private theorem norm_unit {v : V} (h : v ≠ 0) : ‖unit v‖ = 1 := by
  have hn := norm_pos_iff.mpr h
  rw [unit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

private theorem inner_unit_left (v w : V) : ⟪unit v, w⟫ = ‖v‖⁻¹ * ⟪v, w⟫ := by
  rw [unit, real_inner_smul_left]

private theorem inner_unit_right (v w : V) : ⟪v, unit w⟫ = ‖w‖⁻¹ * ⟪v, w⟫ := by
  rw [unit, real_inner_smul_right]

private theorem self_of_norm_one {v : V} (h : ‖v‖ = 1) : ⟪v, v⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, h, one_pow]

private theorem third_direction (u p : V) :
    ∃ q : V, ‖q‖ = 1 ∧ ⟪u, q⟫ = 0 ∧ ⟪p, q⟫ = 0 := by
  let P := Submodule.span ℝ ({u, p} : Set V)
  have hr := Submodule.finrank_add_finrank_orthogonal P
  rw [dimV] at hr
  have hb : Module.finrank ℝ P ≤ 2 := span_pair_rank u p
  obtain ⟨r, hrP, hr₀⟩ : ∃ r ∈ Pᗮ, r ≠ 0 := by
    by_contra! h
    have he : Pᗮ = ⊥ := le_antisymm (fun x hx => by simpa using h x hx) bot_le
    rw [he, finrank_bot] at hr
    omega
  have hnU : u ∈ P := Submodule.subset_span (by simp)
  have hnP : p ∈ P := Submodule.subset_span (by simp)
  have ho := (Submodule.mem_orthogonal P r).mp hrP
  refine ⟨unit r, norm_unit hr₀, ?_, ?_⟩
  · rw [inner_unit_right, ho u hnU, mul_zero]
  · rw [inner_unit_right, ho p hnP, mul_zero]

/-- Gram–Schmidt with the pivot for which the residual mixed product is nonnegative. -/
private theorem three_directions (u v w : V) (hu : ‖u‖ = 1) (hv : v ∉ ℝ ∙ u)
    (huv : 0 ≤ ⟪u, v⟫) (huw : 0 ≤ ⟪u, w⟫)
    (hvw : ⟪u, v⟫ * ⟪u, w⟫ ≤ ⟪v, w⟫) :
    ∃ e : OrthonormalBasis (Fin 3) ℝ V, ∀ k,
      0 ≤ ⟪e k, u⟫ ∧ 0 ≤ ⟪e k, v⟫ ∧ 0 ≤ ⟪e k, w⟫ := by
  let a := ⟪u, v⟫
  let p := v - a • u
  let y := unit p
  have hp : p ≠ 0 := fun h => hv (Submodule.mem_span_singleton.2
    ⟨a, (sub_eq_zero.mp h).symm⟩)
  have hup : ⟪u, p⟫ = 0 := by
    rw [show p = v - a • u from rfl, inner_sub_right, real_inner_smul_right,
      self_of_norm_one hu, mul_one, sub_self]
  have huy : ⟪u, y⟫ = 0 := by rw [show y = unit p from rfl, inner_unit_right, hup, mul_zero]
  have hyy : ‖y‖ = 1 := norm_unit hp
  have hv_eq : v = p + a • u := by dsimp [p]; abel
  obtain ⟨q, hq, huq, hpq⟩ := third_direction u p
  let z := if 0 ≤ ⟪q, w⟫ then q else -q
  have hzz : ‖z‖ = 1 := by
    by_cases h : 0 ≤ ⟪q, w⟫ <;> simp [z, h, hq]
  have huz : ⟪u, z⟫ = 0 := by
    by_cases h : 0 ≤ ⟪q, w⟫ <;> simp [z, h, huq]
  have hpz : ⟪p, z⟫ = 0 := by
    by_cases h : 0 ≤ ⟪q, w⟫ <;> simp [z, h, hpq]
  have hyz : ⟪y, z⟫ = 0 := by rw [show y = unit p from rfl, inner_unit_left, hpz, mul_zero]
  have hzw : 0 ≤ ⟪z, w⟫ := by
    by_cases h : 0 ≤ ⟪q, w⟫
    · simp [z, h]
    · simpa [z, h] using (le_of_lt (lt_of_not_ge h))
  have hzv : ⟪z, v⟫ = 0 := by
    nth_rw 1 [hv_eq]
    rw [inner_add_right, real_inner_smul_right, inner_symm z p, inner_symm z u, hpz, huz]
    ring
  have hyv : 0 ≤ ⟪y, v⟫ := by
    nth_rw 1 [hv_eq]
    rw [inner_add_right, real_inner_smul_right, inner_symm y u, huy, mul_zero, add_zero,
      show y = unit p from rfl, inner_unit_left]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) real_inner_self_nonneg
  have hyw : 0 ≤ ⟪y, w⟫ := by
    rw [show y = unit p from rfl, inner_unit_left, show p = v - a • u from rfl,
      inner_sub_left, real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sub_nonneg.mpr hvw)
  let vec : Fin 3 → V := ![u, y, z]
  have horth : Orthonormal ℝ vec := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [vec, hu, hyy, hzz, huy, huz, hyz, ← inner_symm u y, ← inner_symm u z, ← inner_symm y z]
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ V := by simp
  let b := basisOfOrthonormalOfCardEqFinrank horth hcard
  have hb : (b : Fin 3 → V) = vec := coe_basisOfOrthonormalOfCardEqFinrank horth hcard
  let e := b.toOrthonormalBasis (by rwa [hb])
  have he : (e : Fin 3 → V) = vec := by simpa [e] using hb
  refine ⟨e, ?_⟩
  rw [he]
  intro k
  fin_cases k
  · exact ⟨real_inner_self_nonneg, huv, huw⟩
  · change 0 ≤ ⟪y, u⟫ ∧ 0 ≤ ⟪y, v⟫ ∧ 0 ≤ ⟪y, w⟫
    exact ⟨by rw [inner_symm y u, huy], hyv, hyw⟩
  · change 0 ≤ ⟪z, u⟫ ∧ 0 ≤ ⟪z, v⟫ ∧ 0 ≤ ⟪z, w⟫
    exact ⟨by rw [inner_symm z u, huz], by rw [hzv], hzw⟩

private theorem cone_in_orthant {A : Set V} (ha : Acute A)
    (f : Fin 3 → V →L[ℝ] ℝ) (hf : ∀ x : V, x ∈ A ↔ ∀ k, 0 ≤ f k x) :
    ∃ e : OrthonormalBasis (Fin 3) ℝ V, ∀ x ∈ A, ∀ k, 0 ≤ ⟪e k, x⟫ := by
  classical
  let F : V →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi fun k => (f k).toLinearMap
  have hF (x : V) (k : Fin 3) : F x k = f k x := rfl
  have hi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    have h := LinearMap.mem_ker.mp hx
    have hz (k : Fin 3) : f k x = 0 := congrFun h k
    have hzero := no_antipodes ha ((hf x).mpr fun k => (hz k).ge)
      ((hf (-x)).mpr fun k => by simp [hz k])
    simpa using hzero
  have hrange : Module.finrank ℝ (LinearMap.range F) = Module.finrank ℝ (Fin 3 → ℝ) := by
    rw [LinearMap.finrank_range_of_inj hi, dimV]
    simp
  have hsur : Function.Surjective F :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrange)
  choose g hg using fun k : Fin 3 => hsur (Pi.single k (1 : ℝ))
  have hgcoord (k j : Fin 3) : f k (g j) = (if k = j then 1 else 0) := by
    rw [← hF, hg, Pi.single_apply, eq_comm]
  have hgA (k : Fin 3) : g k ∈ A := (hf _).mpr fun j => by
    rw [hgcoord]
    split <;> norm_num
  have hg₀ (k : Fin 3) : g k ≠ 0 := by
    intro h
    have hk := hgcoord k k
    simp [h] at hk
  let u (k : Fin 3) := unit (g k)
  have hNu (k : Fin 3) : ‖u k‖ = 1 := norm_unit (hg₀ k)
  have huA (k : Fin 3) : u k ∈ A := (hf _).mpr fun j => by
    change 0 ≤ f j (‖g k‖⁻¹ • g k)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ((hf _).mp (hgA k) j)
  have not_span (i j : Fin 3) (h : i ≠ j) : u j ∉ ℝ ∙ u i := by
    intro hm
    obtain ⟨a, ha'⟩ := Submodule.mem_span_singleton.mp hm
    have hj := congrArg (f j) ha'
    simp [u, unit, map_smul, smul_eq_mul, hgcoord, Ne.symm h] at hj
    exact (norm_ne_zero_iff.mpr (hg₀ j)) hj.symm
  have bnd (i j : Fin 3) : ⟪u i, u j⟫ ≤ 1 := by
    simpa [hNu i, hNu j] using real_inner_le_norm (u i) (u j)
  have hk (i j : Fin 3) : 0 ≤ ⟪u i, u j⟫ := ha (huA i) (huA j)
  have good : ∃ (i j k : Fin 3), i ≠ j ∧ (∀ l : Fin 3, l = i ∨ l = j ∨ l = k) ∧
      ⟪u i, u j⟫ * ⟪u i, u k⟫ ≤ ⟪u j, u k⟫ := by
    by_cases h : ⟪u 0, u 1⟫ * ⟪u 0, u 2⟫ ≤ ⟪u 1, u 2⟫
    · exact ⟨0, 1, 2, by decide, by decide, h⟩
    · refine ⟨2, 0, 1, by decide, by decide, ?_⟩
      rw [inner_symm (u 2) (u 0), inner_symm (u 2) (u 1)]
      have h₁ : ⟪u 0, u 1⟫ * ⟪u 0, u 2⟫ ≤ ⟪u 0, u 1⟫ :=
        mul_le_of_le_one_right (hk 0 1) (bnd 0 2)
      have h₂ : ⟪u 0, u 2⟫ * ⟪u 1, u 2⟫ ≤ ⟪u 1, u 2⟫ :=
        mul_le_of_le_one_left (hk 1 2) (bnd 0 2)
      linarith
  obtain ⟨i, j, k, hij, hijk, hh⟩ := good
  obtain ⟨e, he⟩ := three_directions _ _ _ (hNu i) (not_span i j hij) (hk i j) (hk i k) hh
  have hge (l m : Fin 3) : 0 ≤ ⟪e l, g m⟫ := by
    have h : 0 ≤ ⟪e l, u m⟫ := by
      rcases hijk m with rfl | rfl | rfl
      exacts [(he l).1, (he l).2.1, (he l).2.2]
    change 0 ≤ ⟪e l, unit (g m)⟫ at h
    rw [inner_unit_right] at h
    exact nonneg_of_mul_nonneg_right (by simpa only [mul_comm] using h)
      (inv_pos.mpr (norm_pos_iff.mpr (hg₀ m)))
  have sum_g (x : V) : (∑ m, f m x • g m) = x := by
    apply hi
    ext l
    change f l (∑ m, f m x • g m) = f l x
    simp [map_sum, map_smul, smul_eq_mul, hgcoord, mul_ite]
  refine ⟨e, fun x hx l => ?_⟩
  rw [← sum_g x, inner_sum]
  refine Finset.sum_nonneg fun m _ => ?_
  rw [real_inner_smul_right]
  exact mul_nonneg ((hf x).mp hx m) (hge l m)

private theorem bad_rec_empty {S : Set (ℙ ℝ V)} (h : ¬Large S) :
    interior (closure {x : V | Rep S x}) = ∅ := by
  classical
  unfold Large at h
  push Not at h
  obtain ⟨F, hF, hn⟩ := h
  let H (x : V) : Set V := {y | ⟪x, y⟫ = 0}
  have hc (x : V) : IsClosed (H x) := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have he (x : V) (hx : x ≠ 0) : interior (H x) = ∅ := by
    have hH : H x = ((ℝ ∙ x)ᗮ : Set V) :=
      Set.ext fun _ => Submodule.mem_orthogonal_singleton_iff_inner_right.symm
    rw [hH]
    apply submodule_empty_interior
    intro htop
    have hm : x ∈ (ℝ ∙ x)ᗮ := by rw [htop]; trivial
    exact hx (inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hm))
  have hcover : closure {x : V | Rep S x} ⊆ ⋃ v ∈ (F : Set V), H v := by
    apply closure_minimal _ (F.finite_toSet.isClosed_biUnion fun v _ => hc v)
    intro x hx
    obtain ⟨v, hv, hzero⟩ := hn x hx
    exact mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, hzero⟩⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨y, hy, ha⟩ := avoid_finite F H (fun v _ => hc v) (fun v hv => he v (hF v hv))
    isOpen_interior ⟨x, hx⟩
  obtain ⟨v, hv⟩ := mem_iUnion.mp (hcover (interior_subset hy))
  obtain ⟨hvF, hyv⟩ := mem_iUnion.mp hv
  exact ha v hvF hyv

private theorem partition_octahedral (S : Fin 4 → Set (ℙ ℝ V)) (hcover : (⋃ i, S i) = univ)
    (hweak : ∀ i, IsWeaklyOctahedral (S i)) : ∀ i, IsOctahedral (S i) := by
  classical
  have orient (i : Fin 4) : ∃ A : Set V, Acute A ∧
      (Large (S i) → ∀ x, Rep (S i) x → x ∈ A ∨ -x ∈ A) ∧ (¬Large (S i) → A = ∅) := by
    by_cases h : Large (S i)
    · obtain ⟨A, ha, hc⟩ := oriented (hweak i) h
      exact ⟨A, ha, fun _ => hc, fun hn => (hn h).elim⟩
    · exact ⟨∅, by simp [Acute], fun hl => (h hl).elim, fun _ => rfl⟩
  choose A hA hrep hempty using orient
  let C (i : Fin 4) := dual (dual (A i))
  have hc (i : Fin 4) : IsClosed (C i) := closed_dual _
  have hv (i : Fin 4) : Convex ℝ (C i) := (cone_dual (dual (A i))).convex
  have ha (i : Fin 4) : Acute (C i) := acute_double_dual (hA i)
  have h0 (i : Fin 4) : 0 ∈ C i := by simp [C, dual]
  have hcov (x : V) : ∃ i, x ∈ bothSigns (C i) := by
    by_contra hx
    let U : Set V := (⋃ i, bothSigns (C i))ᶜ
    have hu : IsOpen U := (isClosed_iUnion_of_finite fun i => closed_bothSigns (hc i)).isOpen_compl
    have hxU : x ∈ U := by simpa [U, mem_iUnion] using hx
    let B (i : Fin 4) := if Large (S i) then ∅ else closure {y : V | Rep (S i) y}
    have hb (i : Fin 4) : IsClosed (B i) := by
      by_cases hi : Large (S i) <;> simp [B, hi, isClosed_closure]
    have he (i : Fin 4) : interior (B i) = ∅ := by
      by_cases hi : Large (S i) <;> simp [B, hi, bad_rec_empty]
    obtain ⟨y, hy, hyB⟩ := avoid_finite Finset.univ B (fun i _ => hb i) (fun i _ => he i)
      hu ⟨x, hxU⟩
    have hy₀ : y ≠ 0 := by
      rintro rfl
      exact hy (mem_iUnion.mpr ⟨0, Or.inl (h0 0)⟩)
    have hmem : Projectivization.mk ℝ y hy₀ ∈ ⋃ i, S i := by simp [hcover]
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    have hm : Rep (S i) y := ⟨hy₀, hi⟩
    have hl : Large (S i) := by
      by_contra h
      apply hyB i (Finset.mem_univ _)
      have hm' : y ∈ closure {v : V | Rep (S i) v} := subset_closure hm
      simpa [B, h] using hm'
    exact hy (mem_iUnion.mpr ⟨i, (hrep i hl y hm).imp
      (fun h => subset_double_dual _ h) (fun h => subset_double_dual _ h)⟩)
  intro i
  have hl : Large (S i) := by
    by_contra h
    have hsub : C i ⊆ ((⊥ : Submodule ℝ V) : Set V) := by
      intro x hx
      have hdual : -x ∈ dual (A i) := by simp [hempty i h, dual]
      have hneg : 0 ≤ ⟪-x, x⟫ := hx (-x) hdual
      rw [inner_neg_left, neg_nonneg] at hneg
      have hzero := inner_self_eq_zero.mp (le_antisymm hneg real_inner_self_nonneg)
      simpa using hzero
    have hbot : (⊥ : Submodule ℝ V) ≠ ⊤ := by
      intro e
      have he := congrArg (fun P : Submodule ℝ V => Module.finrank ℝ P) e
      simp at he
    obtain ⟨x, hx⟩ := each_interior C hc ha hcov i
    have hbad := interior_mono hsub hx
    rw [submodule_empty_interior ⊥ hbot] at hbad
    exact hbad
  obtain ⟨f, hf⟩ := three_halfspaces C hc hv ha h0 hcov i
  obtain ⟨e, he⟩ := cone_in_orthant (ha i) f hf
  refine ⟨e, ?_⟩
  intro l
  induction l using Projectivization.ind with
  | h x hx =>
    intro hm
    rcases hrep i hl x ⟨hx, hm⟩ with hp | hn
    · exact ⟨x, hx, rfl, he x (subset_double_dual _ hp)⟩
    · have hnx := neg_ne_zero.mpr hx
      refine ⟨-x, hnx, (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mpr
        ⟨-1, neg_one_smul ℝ x⟩, he _ (subset_double_dual _ hn)⟩

end OMA.ProjectivePartition

theorem OMA.solution : type_of% @OMA.S_mo_140413.main := by
  intro S _ hcover hweak
  exact OMA.ProjectivePartition.partition_octahedral S hcover hweak
