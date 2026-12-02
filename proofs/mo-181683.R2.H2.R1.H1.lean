import OMAReductions.R_mo_181683_R2_H2_R1

-- Credit: @The-Little-Bee
-- The identity and real inequalities below follow AndrewG179's quadratic_bound
-- in reductions/mo-181683.R2.lean. We retain the integral quotient and its residue.
theorem OMA.solution : OMA.R_mo_181683_R2_H2_R1.H1 := by
  intro h d hh hd hdiv
  obtain ⟨c, heq⟩ := hdiv
  let T : ℤ := 2*(3*d+h)^2*(2*d+h)
  let e : ℤ := 7*h-6*d+432*c
  have hd0 : 0 < d := by omega
  have hh0 : 0 < h := by omega
  have hT : 0 < T := by dsimp [T]; positivity
  have he : e*T = 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216 := by
    dsimp [e,T]
    linear_combination -216 * heq
  have hhd : 2 ≤ h*d := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (le_of_lt hd0)]
  have hpos : 0 < e*T := by
    rw [he]
    have hu : 4 ≤ (h*d)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hhd) (show 0 ≤ h*d+2 by positivity)]
    nlinarith [show 0 ≤ h^3*d by positivity, show 0 ≤ h^4 by positivity]
  have he1 : 1 ≤ e := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by omega : e ≤ 0) hT.le)) hpos
  have hp : 2*d*(e*T) < 11*h^2*T := by
    rw [he]
    dsimp [T]
    nlinarith [show 0 < h^3*d^2 by positivity, show 0 < h^4*d by positivity,
      show 0 < h^5 by positivity]
  have hsmall : 2*d*e < 11*h^2 := by
    by_contra! hn
    have hb := mul_le_mul_of_nonneg_right hn hT.le
    nlinarith only [hb, hp]
  refine ⟨e, he1, ?_, hsmall, he⟩
  dsimp [e]
  omega
