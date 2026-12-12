import OMAStatements.S_mo_232888

theorem OMA.solution : type_of% @OMA.S_mo_232888.main := by
  intro u v x hu hv
  have hderiv : ∀ ε : ℝ, deriv (fun y => u y + ε * v y) x = deriv u x + ε * deriv v x := by
    intro ε
    have h1 : HasDerivAt u (deriv u x) x := hu.hasDerivAt
    have h2 : HasDerivAt (fun y => ε * v y) (ε * deriv v x) x := hv.hasDerivAt.const_mul ε
    exact (h1.add h2).deriv
  simp_rw [hderiv]
  have hf1 : HasDerivAt (fun ε : ℝ => u x + ε * v x) (v x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v x)).const_add (u x)
  have hf2 : HasDerivAt (fun ε : ℝ => deriv u x + ε * deriv v x) (deriv v x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (deriv v x)).const_add (deriv u x)
  have hprod : HasDerivAt (fun ε : ℝ => (u x + ε * v x) * (deriv u x + ε * deriv v x)) (v x * (deriv u x + 0 * deriv v x) + (u x + 0 * v x) * deriv v x) 0 := hf1.mul hf2
  rw [hprod.deriv]
  ring
