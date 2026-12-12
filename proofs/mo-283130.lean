import OMAStatements.S_mo_283130
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_283130.main := by
  refine ⟨fun K V W _ _ _ _ _ f n => ⟨?_, ?_⟩, fun K V W _ _ _ _ _ m n b c => ⟨?_, ?_⟩⟩
  · intro v v'
    exact TensorProduct.map_tmul f f v v'
  · intro vs
    exact exteriorPower.map_apply_ιMulti f vs
  · intro A
    refine ⟨Matrix.toLin b c A, LinearMap.toMatrix_toLin b c A, fun g hg => ?_⟩
    exact (LinearMap.toMatrix b c).injective (hg.trans (LinearMap.toMatrix_toLin b c A).symm)
  · intro f
    exact LinearMap.toMatrix_transpose f
