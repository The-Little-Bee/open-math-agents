import OMAStatements.S_oeis_a341659
import Mathlib.Order.Interval.Finset.Basic

-- Credit: @The-Little-Bee
-- The factorization is recorded in OEIS A341659 and in desk note #526435.
-- PR #184276 gives the sufficient direction. Here the characterization runs both ways.
namespace OMA.R_oeis_a341659_R2

/-- A pointwise characterization; at q = 2 the factors 2 and q coincide. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ((p ^ 3 - 1).divisors.card = 8 ↔
    ∃ q : ℕ, 2 < q ∧ q.Prime ∧ p = 2 * q + 1 ∧ (p ^ 2 + p + 1).Prime)

/-- The still open simultaneous-primality prediction for these three polynomials,
conditional on the absence of a fixed prime divisor of their product. -/
def H2 : Prop :=
  (∀ l : ℕ, l.Prime → ∃ x : ℤ,
    ¬ (l : ℤ) ∣ x * (2 * x + 1) * ((2 * x + 1) ^ 2 + (2 * x + 1) + 1)) →
  ∀ b : ℕ, ∃ q : ℕ, b < q ∧ q.Prime ∧ (2 * q + 1).Prime ∧
    ((2 * q + 1) ^ 2 + (2 * q + 1) + 1).Prime

/-- At x = -1 the three values are -1, -1 and 1. -/
theorem no_fixed_prime (l : ℕ) (hl : l.Prime) :
    ∃ x : ℤ, ¬ (l : ℤ) ∣ x * (2 * x + 1) * ((2 * x + 1) ^ 2 + (2 * x + 1) + 1) := by
  refine ⟨-1, ?_⟩
  change ¬ (l : ℤ) ∣ (1 : ℤ)
  intro h
  exact hl.not_dvd_one (Int.natCast_dvd_natCast.mp h)

/-- The affine change of variable preserves unboundedness in both directions. -/
theorem infinite_iff_prime_triples (h : H1) :
    (Set.Infinite {p : ℕ | p.Prime ∧ (p ^ 3 - 1).divisors.card = 8}) ↔
    ∀ b : ℕ, ∃ q : ℕ, b < q ∧ q.Prime ∧ (2 * q + 1).Prime ∧
      ((2 * q + 1) ^ 2 + (2 * q + 1) + 1).Prime := by
  constructor
  · intro hinf b
    obtain ⟨p, hp, hb⟩ := hinf.exists_gt (2 * b + 1)
    obtain ⟨hp, hc⟩ := hp
    obtain ⟨q, _, hq, rfl, hr⟩ := (h p hp).mp hc
    exact ⟨q, by omega, hq, hp, hr⟩
  · intro hprimes
    apply Set.infinite_of_forall_exists_gt
    intro b
    obtain ⟨q, hb, hq, hp, hr⟩ := hprimes (b + 2)
    exact ⟨2 * q + 1, ⟨hp, (h _ hp).mpr ⟨q, by omega, hq, rfl, hr⟩⟩, by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341659.main := by
  intro hcount hprimes
  exact (infinite_iff_prime_triples hcount).mpr (hprimes no_fixed_prime)

end OMA.R_oeis_a341659_R2
