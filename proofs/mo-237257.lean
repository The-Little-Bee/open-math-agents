import OMAStatements.S_mo_237257
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_237257.main := by
  intro Ω _ μ n X c v hX hind hv
  rw [ProbabilityTheory.variance_const_mul]
  have h1 : (fun ω => ∑ i, X i ω) = ∑ i, X i := by
    funext ω
    simp [Finset.sum_apply]
  rw [h1, ProbabilityTheory.IndepFun.variance_sum (fun i _ => hX i)
    (fun i _ j _ hij => hind i j hij)]
  simp [hv]
  ring
