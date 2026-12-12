import OMAStatements.S_mo_358157
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_358157.main := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ i hc hinj
  -- images of closed sets are countable unions of compact (hence closed) sets
  have hclosed : ∀ F : Set X, IsClosed F → MeasurableSet (i '' F) := by
    intro F hF
    have hFe : F = ⋃ n, F ∩ compactCovering X n := by
      rw [← Set.inter_iUnion, iUnion_compactCovering, Set.inter_univ]
    rw [hFe, Set.image_iUnion]
    refine MeasurableSet.iUnion fun n => ?_
    have hK : IsCompact (F ∩ compactCovering X n) :=
      (isCompact_compactCovering X n).inter_left hF
    exact ((hK.image hc).isClosed).measurableSet
  have hrange : MeasurableSet (Set.range i) := by
    rw [← Set.image_univ]
    exact hclosed _ isClosed_univ
  have himg : ∀ s : Set X, MeasurableSet s → MeasurableSet (i '' s) := by
    intro s hs
    rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed] at hs
    refine MeasurableSpace.generateFrom_induction (C := {s : Set X | IsClosed s})
      (p := fun s _ => MeasurableSet (i '' s)) ?_ ?_ ?_ ?_ s hs
    · intro t ht _
      exact hclosed t ht
    · simp
    · intro t _ ht
      rw [Set.image_compl_eq_range_sdiff_image hinj]
      exact hrange.diff ht
    · intro f _ hf
      rw [Set.image_iUnion]
      exact MeasurableSet.iUnion hf
  have hemb : MeasurableEmbedding i := ⟨hinj, hc.measurable, fun s hs => himg s hs⟩
  refine ⟨hemb, hemb.equivRange, fun x => ?_⟩
  rw [MeasurableEmbedding.equivRange_apply]
