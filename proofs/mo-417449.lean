import OMAStatements.S_mo_417449
import Mathlib

theorem W246_closure {A : Type*} [CommRing A] (m : Ideal A) (J : Ideal A)
    (hH : IsHausdorff m (A ⧸ J)) :
    Ideal.comap (algebraMap A (AdicCompletion m A))
      (J.map (algebraMap A (AdicCompletion m A))) ≤ J := by
  intro x hx
  rw [Ideal.mem_comap] at hx
  have hk : ∀ k : ℕ, x ∈ J ⊔ m ^ k := by
    intro k
    have h1 := Ideal.mem_map_of_mem ((AdicCompletion.evalₐ m k : AdicCompletion m A →ₐ[A] A ⧸ m ^ k) :
      AdicCompletion m A →+* A ⧸ m ^ k) hx
    rw [Ideal.map_map, AlgHom.comp_algebraMap, Ideal.Quotient.algebraMap_eq] at h1
    have h2 : ((AdicCompletion.evalₐ m k : AdicCompletion m A →ₐ[A] A ⧸ m ^ k) :
        AdicCompletion m A →+* A ⧸ m ^ k) (algebraMap A (AdicCompletion m A) x) =
        Ideal.Quotient.mk (m ^ k) x := by
      simp only [AlgHom.coe_toRingHom, AlgHom.commutes, Ideal.Quotient.algebraMap_eq]
    rw [h2, Ideal.mem_quotient_iff_mem_sup] at h1
    exact h1
  have h0 : (Ideal.Quotient.mk J x : A ⧸ J) = 0 := by
    apply hH.haus
    intro k
    rw [SModEq.zero]
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hk k)
    have : (Ideal.Quotient.mk J (y + z) : A ⧸ J) = z • (1 : A ⧸ J) := by
      rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, map_add,
        Ideal.Quotient.eq_zero_iff_mem.2 hy, zero_add]
    rw [this]
    exact Submodule.smul_mem_smul hz trivial
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

theorem OMA.solution : type_of% @OMA.S_mo_417449.main := by
  intro A _ _ hN
  constructor
  · intro hA J _
    infer_instance
  · intro hH
    rw [isNoetherianRing_iff, isNoetherian_def]
    intro I
    set F : Set (Ideal (AdicCompletion (IsLocalRing.maximalIdeal A) A)) :=
      {K | ∃ J : Ideal A, J.FG ∧ J ≤ I ∧
        K = J.map (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A))} with hF
    have hFne : F.Nonempty := ⟨_, ⊥, Submodule.fg_bot, bot_le, rfl⟩
    have hnoeth : IsNoetherian (AdicCompletion (IsLocalRing.maximalIdeal A) A)
        (AdicCompletion (IsLocalRing.maximalIdeal A) A) := isNoetherianRing_iff.1 hN
    obtain ⟨K, ⟨J0, hfg, hJI, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 hnoeth F hFne
    have hIJ : I ≤ J0 := by
      intro x hx
      set J1 := J0 ⊔ Ideal.span {x} with hJ1
      have hfg1 : J1.FG := Submodule.FG.sup hfg (Submodule.fg_span_singleton x)
      have hJ1I : J1 ≤ I := sup_le hJI ((Ideal.span_singleton_le_iff_mem I).2 hx)
      have hmem : J1.map (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A)) ∈ F :=
        ⟨J1, hfg1, hJ1I, rfl⟩
      have hle : J0.map (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A)) ≤
          J1.map (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A)) :=
        Ideal.map_mono le_sup_left
      have heq : J1.map (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A)) ≤
          J0.map (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A)) := by
        by_contra hc
        exact hmax _ hmem (lt_of_le_not_ge hle hc)
      apply W246_closure _ J0 (hH J0 hfg)
      rw [Ideal.mem_comap]
      apply heq
      apply Ideal.mem_map_of_mem
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)
    have : I = J0 := le_antisymm hIJ hJI
    rw [this]
    exact hfg
