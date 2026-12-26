import OMAReductions.R_oeis_a234451_R1_H2_R1_H4_R1_H2_R1

-- Credit: @The-Little-Bee. The parent reduction is by @ksepehr.
-- Separate the three primality certificates so each can be checked independently.
namespace OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H2_R1_H1_R1

def H1 : Prop := Nat.Prime (2 ^ 4552 + 3)
def H2 : Prop := Nat.Prime (2 ^ 4060 + 3)
def H3 : Prop := Nat.Prime (2 ^ 4062 + 3)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H2_R1.H1 :=
  fun h₁ h₂ h₃ => ⟨h₁, h₂, h₃⟩

end OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H2_R1_H1_R1
