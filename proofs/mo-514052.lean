import OMAStatements.S_mo_514052

open Matrix OMA.S_mo_514052 in
theorem OMA.solution : type_of% @OMA.S_mo_514052.main := by
  intro x y r hr W k
  let N : Mat := Matrix.of fun i j =>
    ![1 / r i, (r i ^ 2 - x i ^ 2 - y i ^ 2) / 2 / r i, x i / r i, y i / r i] j
  let B : Mat := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  let e : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hWeq : W = N * B * Nᵀ := by
    ext i j
    have hri := (hr i).ne'
    have hrj := (hr j).ne'
    simp [W, weight, N, B, Matrix.mul_apply, Fin.sum_univ_four]
    field_simp <;> ring
  have hk : k = N *ᵥ e := by
    funext i
    simp [k, curvature, N, e, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hBB : B * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_four]
  have key : W.det ≠ 0 → ∀ z, W *ᵥ z = k → dotProduct k z = 0 := by
    intro hdet z hz
    have hN : N.det ≠ 0 := by
      intro h0
      apply hdet
      rw [hWeq, det_mul, det_mul, det_transpose, h0]
      ring
    have hNu : IsUnit N.det := isUnit_iff_ne_zero.mpr hN
    have h1 : (N * B * Nᵀ) *ᵥ z = N *ᵥ e := by rw [← hWeq, hz, hk]
    have h2 : (B * Nᵀ) *ᵥ z = e := by
      have := congrArg (fun v => N⁻¹ *ᵥ v) h1
      simp only [mulVec_mulVec] at this
      rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul N hNu, Matrix.one_mul,
        one_mulVec] at this
    have h3 : Nᵀ *ᵥ z = B *ᵥ e := by
      rw [← h2, mulVec_mulVec, ← Matrix.mul_assoc, hBB, Matrix.one_mul]
    rw [hk, ← vecMul_transpose, ← dotProduct_mulVec, h3]
    simp [e, B, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨?_, ?_⟩
  · intro hdet
    rw [laplacian, sub_sub_cancel]
    apply key hdet
    rw [mulVec_mulVec, mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  · intro htan
    have hWA : W = completeLaplacian - (2 : ℝ) • (1 : Mat) := by
      ext i j
      have hri := (hr i).ne'
      have hrj := (hr j).ne'
      by_cases hij : i = j
      · subst hij
        simp [W, weight, completeLaplacian]
        field_simp <;> ring
      · have h := htan i j hij
        simp [W, weight, completeLaplacian, hij, h, Matrix.one_apply]
        field_simp <;> ring
    have hWW : W * W = (4 : ℝ) • (1 : Mat) := by
      rw [hWA]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [completeLaplacian, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> norm_num
    have hdet : W.det ≠ 0 := by
      have h4 : W.det * W.det = 256 := by
        rw [← det_mul, hWW, det_smul, det_one]
        norm_num
      intro h0
      rw [h0] at h4
      norm_num at h4
    have hz : W *ᵥ ((1 / 4 : ℝ) • (W *ᵥ k)) = k := by
      rw [mulVec_smul, mulVec_mulVec, hWW, smul_mulVec, one_mulVec, smul_smul]
      norm_num
    have h := key hdet _ hz
    rw [dotProduct_smul, smul_eq_mul] at h
    rw [← hWA]
    linarith
