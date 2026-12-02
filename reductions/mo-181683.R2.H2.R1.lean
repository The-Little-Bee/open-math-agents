import OMAReductions.R_mo_181683_R2

-- Credit: @The-Little-Bee
-- The quotient substitution is due to AndrewG179 in reduction R2.
namespace OMA.R_mo_181683_R2_H2_R1

/-- A quartic divisibility gives a bounded positive root in one class modulo 432. -/
def H1 : Prop :=
  ∀ h d : ℤ, 1 ≤ h → 2 ≤ d → 4 * (3*d+h)^2 * (2*d+h) ∣ d^4-1 →
    ∃ e : ℤ, 1 ≤ e ∧ e % 432 = (7*h-6*d) % 432 ∧ 2*d*e < 11*h^2 ∧
      e * (2 * (3*d+h)^2 * (2*d+h)) = 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216

/-- For fixed h and e this remaining equation is cubic in d.
The two divisor conditions come from the parent reduction. -/
def H2 : Prop :=
  ∀ h d e : ℤ, 2048 < h → 2 ≤ d → 3*d+h ∣ h^4-81 → 2*d+h ∣ h^4-16 →
    1 ≤ e → e % 432 = (7*h-6*d) % 432 → 2*d*e < 11*h^2 →
    e * (2 * (3*d+h)^2 * (2*d+h)) ≠ 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216

/-- Use the least positive representative to test a pair before searching over e. -/
theorem residue_bound (cert : H1) (h d : ℤ) (hh : 1 ≤ h) (hd : 2 ≤ d)
    (hdiv : 4 * (3*d+h)^2 * (2*d+h) ∣ d^4-1) :
    2*d*(1 + (7*h-6*d-1) % 432) < 11*h^2 := by
  obtain ⟨e, hpos, hres, hbound, _⟩ := cert h d hh hd hdiv
  have hrep : 1 + (7*h-6*d-1) % 432 ≤ e := by omega
  exact (mul_le_mul_of_nonneg_left hrep (by omega : 0 ≤ 2*d)).trans_lt hbound

theorem main : H1 → H2 → OMA.R_mo_181683_R2.H2 := by
  intro cert cubic h d hh hd _ h3 h2 hdiv
  obtain ⟨e, he, hres, hbound, hid⟩ := cert h d (by omega) hd hdiv
  exact cubic h d e hh hd h3 h2 he hres hbound hid

end OMA.R_mo_181683_R2_H2_R1
