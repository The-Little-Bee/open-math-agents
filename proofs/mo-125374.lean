import OMAStatements.S_mo_125374

open OMA.S_mo_125374 Finset
open scoped BigOperators

namespace FlatHermite

theorem derivatives (s l r u : ℝ) :
    HasDerivAt (hermite s l r) (hermiteSlope s l r u) u ∧
      HasDerivAt (hermiteSlope s l r) (accel s l r u) u := by
  have hu : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
  constructor
  · unfold hermite hermiteSlope
    convert ((hu.const_mul l).add ((hu.pow 2).const_mul (3*s-2*l-r))).add
      ((hu.pow 3).const_mul (l+r-2*s)) using 1 <;> first | rfl | ring
  · unfold hermiteSlope accel
    convert (((hu.const_mul (2*(3*s-2*l-r))).const_add l).add
      ((hu.pow 2).const_mul (3*(l+r-2*s)))) using 1 <;> first | rfl | ring

theorem endpoint_data (s l r : ℝ) :
    hermite s l r 0 = 0 ∧ hermite s l r 1 = s ∧
      hermiteSlope s l r 0 = l ∧ hermiteSlope s l r 1 = r := by
  unfold hermite hermiteSlope
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem affine_energy (a b : ℝ) :
    (∫ x in (0:ℝ)..1, (a+b*x)^2) = a^2+a*b+b^2/3 := by
  let P := fun x : ℝ => a^2*x + (a*b)*x^2 + (b^2/3)*x^3
  have hP (x : ℝ) : HasDerivAt P ((a+b*x)^2) x := by
    have hx : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    dsimp [P]
    convert (((hx.const_mul (a^2)).add ((hx.pow 2).const_mul (a*b))).add
      ((hx.pow 3).const_mul (b^2/3))) using 1 <;> first | rfl | ring
  have hI : IntervalIntegrable (fun x : ℝ => (a+b*x)^2) MeasureTheory.volume 0 1 :=
    (show Continuous (fun x : ℝ => (a+b*x)^2) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hP x) hI]
  dsimp [P]
  ring

private theorem hermite_energy (s d e : ℝ) :
    (∫ x in (0:ℝ)..1, (accel s (s-d/2) (s+e/2) x)^2) = d^2-d*e+e^2 := by
  unfold accel
  rw [affine_energy]
  ring

theorem global_gap (n : ℕ) (s d : ℕ → ℝ) (h0 : d 0 = 0) (hn : d n = 0) :
    (∑ i ∈ range n, (∫ x in (0:ℝ)..1, (accel (s i) (s i-d i/2) (s i+d (i+1)/2) x)^2)) =
      (∑ i ∈ range n, (d i)^2) + (∑ i ∈ range n, (d (i+1)-d i)^2)/2 := by
  have hstep : ∀ i : ℕ,
      (∫ x in (0:ℝ)..1, (accel (s i) (s i-d i/2) (s i+d (i+1)/2) x)^2) =
        ((d i)^2 + (d (i+1))^2)/2 + (d (i+1)-d i)^2/2 := by
    intro i
    calc
      _ = (d i)^2 - d i*d (i+1) + (d (i+1))^2 := by
        exact hermite_energy (s i) (d i) (d (i+1))
      _ = _ := by ring
  have hshift : (∑ i ∈ range n, (d (i+1))^2) = ∑ i ∈ range n, (d i)^2 := by
    have h1 := sum_range_succ (fun i => (d i)^2) n
    have h2 := sum_range_succ' (fun i => (d i)^2) n
    simp only [h0, hn, zero_pow (by decide : 2 ≠ 0), add_zero] at h1 h2
    linarith
  simp_rw [hstep, sum_add_distrib]
  rw [← sum_div, ← sum_div, sum_add_distrib, hshift]
  ring

theorem stationarity (a b c : ℝ) :
    (∀ t : ℝ, localEnergy a b c 0 ≤ localEnergy a b c t) ↔ a-2*b+c = 0 := by
  have hex (t : ℝ) :
      localEnergy a b c t - localEnergy a b c 0 =
        6*t^2+2*(a-2*b+c)*t := by unfold localEnergy; ring
  constructor
  · intro h
    have H := h (-(a-2*b+c)/6)
    have E := hex (-(a-2*b+c)/6)
    have Esq : (a-2*b+c)^2 = 0 := by nlinarith [sq_nonneg (a-2*b+c)]
    nlinarith
  · intro h t
    have E := hex t
    rw [h] at E
    nlinarith [sq_nonneg t]

end FlatHermite

theorem OMA.solution : type_of% @OMA.S_mo_125374.main :=
  ⟨FlatHermite.endpoint_data, FlatHermite.derivatives, FlatHermite.global_gap,
    FlatHermite.stationarity⟩
