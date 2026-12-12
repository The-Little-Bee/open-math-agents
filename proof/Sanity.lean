import Chunk

/-! Independent positive and negative regression cases for the boolean checks. -/
namespace PrimeStep

-- The final extra point for e = 4062. Change one coordinate or one bit count.
example : check 5307481 25037 8 4522638 511921 14 = true := by decide +kernel
example : check 5307481 25037 8 4522639 511921 14 = false := by decide +kernel
example : check 5307481 25037 8 4522638 511921 15 = false := by decide +kernel

-- The coordinate tests alone would hold on the all-zero triple and on
-- this nonzero triple over a composite modulus. Both have nonunit Z.
example : finish 35 2 1 ⟨0,0,0⟩ = false := by decide +kernel
example : finish 35 2 1 ⟨15,15,5⟩ = false := by decide +kernel

-- Boundaries must agree in every coordinate.
example : same ⟨4,8,2⟩ ⟨4,8,2⟩ = true := by decide +kernel
example : same ⟨4,8,2⟩ ⟨4,8,3⟩ = false := by decide +kernel
end PrimeStep
