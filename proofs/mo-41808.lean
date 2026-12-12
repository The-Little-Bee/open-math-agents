import OMAStatements.S_mo_41808

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_41808.main := by
  intro n M hM
  dsimp only
  try simp only [Unitary.coe_star]
  set h := hM.isHermitian with hh
  set U : Matrix (Fin n) (Fin n) ℝ := ((h.eigenvectorUnitary : unitaryGroup (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ) with hU
  set D : Matrix (Fin n) (Fin n) ℝ := diagonal (Real.sqrt ∘ h.eigenvalues) with hD
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hstar : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hnn : ∀ i, 0 ≤ h.eigenvalues i := hM.eigenvalues_nonneg
  have hDD : D * D = diagonal h.eigenvalues := by
    rw [hD, diagonal_mul_diagonal]
    congr 1
    funext i
    simp [Real.mul_self_sqrt (hnn i)]
  have hDT : Dᵀ = D := by rw [hD]; exact diagonal_transpose _
  have hM' : M = U * diagonal h.eigenvalues * star U := by
    conv_lhs => rw [h.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, U]
  refine ⟨?_, ?_, ?_⟩
  · rw [transpose_mul, hDT, ← hstar, hM', Matrix.mul_assoc, ← Matrix.mul_assoc D D, hDD,
      Matrix.mul_assoc]
  · rw [star_eq_conjTranspose]
    exact (PosSemidef.diagonal (fun i => by simp [Real.sqrt_nonneg])).mul_mul_conjTranspose_same U
  · rw [hM']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul, ← Matrix.mul_assoc D D, hDD]
