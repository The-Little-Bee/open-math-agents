import OMAStatements.S_mo_272830
import Mathlib

namespace OMA.W263

open scoped ContDiff Manifold

theorem logcomp {N : Type*} [TopologicalSpace N] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H N] (f : N → ℝ) (hf : ContMDiff I (𝓘(ℝ, ℝ)) ∞ f) (hp : ∀ x, 0 < f x) :
    ContMDiff I (𝓘(ℝ, ℝ)) ∞ (fun x => Real.log (f x)) := by
  intro x
  have h1 : ContDiffAt ℝ ∞ Real.log (f x) := Real.contDiffAt_log.mpr (hp x).ne'
  exact h1.contMDiffAt.comp x (hf x)

end OMA.W263

open scoped ContDiff Manifold in
theorem OMA.solution : type_of% @OMA.S_mo_272830.main := by
  intro n M _ _ _ _ _ _
  refine ⟨{ toFun := fun f => ⟨fun x => Real.exp (f.val x),
              Real.contDiff_exp.comp_contMDiff f.2, fun x => Real.exp_pos _⟩
            invFun := fun g => ⟨fun x => Real.log (g.val x), OMA.W263.logcomp _ g.2.1 g.2.2⟩
            left_inv := ?_
            right_inv := ?_ }, ?_, ?_, ?_⟩
  · intro f; apply Subtype.ext; funext x; simp
  · intro g; apply Subtype.ext; funext x; simp [Real.exp_log (g.2.2 x)]
  · intro f x; rfl
  · intro c hc
    exact Real.contDiff_exp.comp_contMDiff hc
  · intro c hc
    exact OMA.W263.logcomp _ hc (fun p => (c p.1).2.2 p.2)
