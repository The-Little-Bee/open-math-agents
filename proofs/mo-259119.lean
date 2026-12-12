import OMAStatements.S_mo_259119

theorem OMA.solution : type_of% @OMA.S_mo_259119.main := by
  intro z x y
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · congr 1; funext n; congr 1; funext m
    rw [mul_add, Real.cos_add_int_mul_two_pi]
  · congr 1; funext n; congr 1; funext m
    rw [mul_neg, Real.cos_neg]
  · congr 1; funext n; congr 1; funext m
    rw [mul_add, Real.cos_add_int_mul_two_pi]
  · congr 1; funext n; congr 1; funext m
    rw [mul_neg, Real.cos_neg]
