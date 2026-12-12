import OMAStatements.S_mo_416421

open OMA.S_mo_416421 in
theorem OMA.solution : type_of% @OMA.S_mo_416421.main := by
  intro x y
  unfold h₁ h₂ h₃ p₁ p₂ p₃
  exact ⟨by ring, by ring, by ring⟩
