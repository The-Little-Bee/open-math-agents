import OMAStatements.S_mo_57501
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_57501.main := by
  rintro ⟨q, h1, -, h3⟩
  rw [one_mul, one_mul, one_mul] at h3
  subst h3
  have := congrArg QuaternionAlgebra.re h1
  rw [Quaternion.re_mul, Quaternion.re_mul] at this
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at this
  simp [OMA.S_mo_57501.qi, OMA.S_mo_57501.qj] at this
  norm_num at this
