import OMAStatements.S_mo_44926
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_44926.main := by
  intro n A hA
  have := hA.det_mul_star_det
  simpa using this
