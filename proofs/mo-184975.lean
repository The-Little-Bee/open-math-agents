import OMAStatements.S_mo_184975

open OMA.S_mo_184975 Filter Set
open scoped Topology

namespace RadialBarrier

private theorem log_pos {r : ℝ} (hr : 0 < r) (hr' : r < 1) : 0 < radiusLog r :=
  neg_pos.2 (Real.log_neg hr hr')

private theorem log_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt radiusLog (-r⁻¹) r :=
  (Real.hasDerivAt_log hr.ne').neg

private theorem primitive_derivative (η s : ℝ) (hs : 0 < s) :
    HasDerivAt (logPrimitive η) (s^(-η)) s := by
  by_cases hη : η=1
  · subst η
    rw [show logPrimitive 1 = Real.log from funext (fun _ => if_pos rfl)]
    simpa [Real.rpow_neg hs.le] using Real.hasDerivAt_log hs.ne'
  · have he : 1-η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
    have h := (Real.hasDerivAt_rpow_const (p := 1-η) (Or.inl hs.ne')).div_const (1-η)
    have hs' : (1-η)*s^((1-η)-1)/(1-η) = s^(-η) := by
      rw [show (1-η)-1 = -η by ring]
      field_simp [he]
    rw [show logPrimitive η = (fun x : ℝ => x^(1-η)/(1-η)) from
      funext (fun _ => if_neg hη)]
    exact hs' ▸ h

private theorem barrier_derivative (η r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    HasDerivAt (radialPotential η) (radialSlope η r) r := by
  have h := (primitive_derivative η (radiusLog r) (log_pos hr hr')).comp r (log_deriv hr)
  have he : (radiusLog r)^(-η) * -r⁻¹ = radialSlope η r := by
    simp [radialSlope,radialDensity,div_eq_mul_inv,mul_neg,neg_mul]
  exact he ▸ h

private theorem density_derivative (η r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    HasDerivAt (radialDensity η) (η*radialDensity η r/(r*radiusLog r)) r := by
  have hL := log_pos hr hr'
  have h := (Real.hasDerivAt_rpow_const (p := -η) (Or.inl hL.ne')).comp r (log_deriv hr)
  have he : -η * (radiusLog r)^(-η-1) * -r⁻¹ = η*radialDensity η r/(r*radiusLog r) := by
    rw [Real.rpow_sub hL,Real.rpow_one]
    unfold radialDensity
    field_simp [hr.ne',hL.ne']
  exact he ▸ h

private theorem slope_derivative (η r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    HasDerivAt (radialSlope η) (radialCurvature η r) r := by
  have h := (density_derivative η r hr hr').neg.div (hasDerivAt_id r) hr.ne'
  have he : (-(η*radialDensity η r/(r*radiusLog r))*r - (-radialDensity η r)*1)/r^2 =
      radialCurvature η r := by
    unfold radialCurvature transverseRatio
    field_simp [hr.ne',(log_pos hr hr').ne']
    ring
  exact he ▸ h

private theorem slope_negative (η r : ℝ) (hr : 0 < r) (hr' : r < 1) : radialSlope η r < 0 :=
  div_neg_of_neg_of_pos (neg_lt_zero.2 (Real.rpow_pos_of_pos (log_pos hr hr') _)) hr

private theorem generator (η r a b : ℝ) (hr : 0 < r) (hr' : r < 1) :
    a*radialCurvature η r/2+b*radialSlope η r/(2*r) = (a*transverseRatio η r-b)*radialDensity η r/(2*r^2) ∧
    (a*transverseRatio η r ≤ b → a*radialCurvature η r/2+b*radialSlope η r/(2*r) ≤ 0) := by
  have h : a*radialCurvature η r/2+b*radialSlope η r/(2*r) =
      (a*transverseRatio η r-b)*radialDensity η r/(2*r^2) := by
    unfold radialCurvature radialSlope
    field_simp [hr.ne']
    ring
  refine ⟨h,fun hab => ?_⟩
  rw [h]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hab) (Real.rpow_pos_of_pos (log_pos hr hr') _).le)
    (by positivity)

private theorem barrier_antitone (η : ℝ) : StrictAntiOn (radialPotential η) (Ioo (0:ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro r hr
    exact (barrier_derivative η r hr.1 hr.2).continuousAt.continuousWithinAt
  · intro r hr
    rw [isOpen_Ioo.interior_eq] at hr
    rw [(barrier_derivative η r hr.1 hr.2).deriv]
    exact slope_negative η r hr.1 hr.2

private theorem bound_between (η R r e : ℝ) (he : 0 < e) (her : e < r) (hrR : r < R)
    (hR : R < 1) : 0 < annulusRatio η R r e ∧ annulusRatio η R r e < 1 := by
  have hr : 0 < r := he.trans her
  have hER := barrier_antitone η (show e ∈ Ioo (0:ℝ) 1 from ⟨he,her.trans (hrR.trans hR)⟩)
    (show R ∈ Ioo (0:ℝ) 1 from ⟨hr.trans hrR,hR⟩) (her.trans hrR)
  have hRR := barrier_antitone η (show r ∈ Ioo (0:ℝ) 1 from ⟨hr,hrR.trans hR⟩)
    (show R ∈ Ioo (0:ℝ) 1 from ⟨hr.trans hrR,hR⟩) hrR
  have hER' := barrier_antitone η (show e ∈ Ioo (0:ℝ) 1 from ⟨he,her.trans (hrR.trans hR)⟩)
    (show r ∈ Ioo (0:ℝ) 1 from ⟨hr,hrR.trans hR⟩) her
  refine ⟨div_pos (sub_pos.2 hRR) (sub_pos.2 hER),?_⟩
  unfold annulusRatio
  exact (div_lt_one (sub_pos.2 hER)).2 (sub_lt_sub_right hER' _)

private theorem radius_log_limit : Tendsto radiusLog (𝓝[>] (0:ℝ)) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

private theorem barrier_diverges (η : ℝ) (hη : η ≤ 1) :
    Tendsto (radialPotential η) (𝓝[>] (0:ℝ)) atTop := by
  by_cases he : η=1
  · rw [show radialPotential η = Real.log ∘ radiusLog from funext (fun _ => if_pos he)]
    exact Real.tendsto_log_atTop.comp radius_log_limit
  · have hpos : 0 < 1-η := sub_pos.2 (lt_of_le_of_ne hη he)
    have h := ((tendsto_rpow_atTop hpos).comp radius_log_limit).atTop_div_const hpos
    rw [show radialPotential η = (fun x => radiusLog x^(1-η)/(1-η)) from
      funext (fun _ => if_neg he)]
    exact h

private theorem no_hit_limit (η R r : ℝ) (hη : η ≤ 1) :
    Tendsto (annulusRatio η R r) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun e => radialPotential η e-radialPotential η R) (𝓝[>] (0:ℝ)) atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right _ (-radialPotential η R) (barrier_diverges η hη)
  have ht := (tendsto_inv_atTop_zero.comp h).const_mul (radialPotential η r-radialPotential η R)
  change Tendsto (fun e => (radialPotential η r-radialPotential η R)/
    (radialPotential η e-radialPotential η R)) (𝓝[>] (0:ℝ)) (𝓝 0)
  simpa [Function.comp_def,div_eq_mul_inv] using ht

private theorem hits_limit (η R r : ℝ) (hη : 1 < η) (hr : 0 < r) (hrR : r < R) (hR : R < 1) :
    Tendsto (annulusRatio η R r) (𝓝[>] 0) (𝓝 (1-(radiusLog r/radiusLog R)^(1-η))) ∧
      0 < 1-(radiusLog r/radiusLog R)^(1-η) ∧
      1-(radiusLog r/radiusLog R)^(1-η) < 1 := by
  have hRpos := hr.trans hrR
  have hLr := log_pos hr (hrR.trans hR)
  have hLR := log_pos hRpos hR
  have hneg : radialPotential η R < 0 := by
    unfold radialPotential logPrimitive
    rw [if_neg (ne_of_gt hη)]
    exact div_neg_of_pos_of_neg (Real.rpow_pos_of_pos (log_pos hRpos hR) _) (sub_neg.2 hη)
  have hpow : Tendsto (fun r => radiusLog r^(1-η)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [neg_sub,Function.comp_def] using
      (tendsto_rpow_neg_atTop (sub_pos.2 hη)).comp radius_log_limit
  have hbar : Tendsto (radialPotential η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [show radialPotential η = (fun x => radiusLog x^(1-η)/(1-η)) from
      funext (fun _ => if_neg (ne_of_gt hη))]
    simpa using hpow.div_const (1-η)
  have hd : Tendsto (fun e => radialPotential η e-radialPotential η R) (𝓝[>] (0:ℝ)) (𝓝 (-radialPotential η R)) := by
    simpa using hbar.sub (tendsto_const_nhds (x := radialPotential η R))
  have hlt := barrier_antitone η (show r ∈ Ioo (0:ℝ) 1 from ⟨hr,hrR.trans hR⟩)
    (show R ∈ Ioo (0:ℝ) 1 from ⟨hRpos,hR⟩) hrR
  have he : 1-(radiusLog r/radiusLog R)^(1-η) =
      (radialPotential η r-radialPotential η R)/(-radialPotential η R) := by
    unfold radialPotential logPrimitive
    rw [if_neg (ne_of_gt hη),if_neg (ne_of_gt hη),Real.div_rpow hLr.le hLR.le]
    have hh : radiusLog R^(1-η) ≠ 0 := (Real.rpow_pos_of_pos hLR _).ne'
    field_simp [hh,(sub_neg.2 hη).ne]
    ring
  rw [he]
  refine ⟨tendsto_const_nhds.div hd ((neg_pos.2 hneg).ne'),
    div_pos (sub_pos.2 hlt) (neg_pos.2 hneg),?_⟩
  have hrneg : radialPotential η r < 0 := by
    unfold radialPotential logPrimitive
    rw [if_neg (ne_of_gt hη)]
    exact div_neg_of_pos_of_neg (Real.rpow_pos_of_pos hLr _) (sub_neg.2 hη)
  exact (div_lt_one (neg_pos.2 hneg)).2 (by linarith)

private theorem ratio_limit (η : ℝ) : Tendsto (transverseRatio η) (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_inv_atTop_zero.comp radius_log_limit).const_mul η
  change Tendsto (fun e => 1-η/radiusLog e) (𝓝[>] (0:ℝ)) (𝓝 1)
  simpa [Function.comp_def,div_eq_mul_inv] using (tendsto_const_nhds (x := (1:ℝ))).sub h

private theorem ratio_elliptic (η r : ℝ) (hη : 1 < η) (hr : 0 < r)
    (hr' : r < Real.exp (-2*η)) : (1/2:ℝ) < transverseRatio η r ∧ transverseRatio η r < 1 := by
  have he := Real.log_lt_log hr hr'
  rw [Real.log_exp] at he
  have hL : 2*η < radiusLog r := by unfold radiusLog; linarith
  have hLpos : 0 < radiusLog r := by linarith
  have hdiv := (div_lt_iff₀ hLpos).2 (show η < (1/2)*radiusLog r by linarith)
  have hdivpos : 0 < η/radiusLog r := div_pos (by linarith) hLpos
  unfold transverseRatio
  constructor <;> linarith

private theorem no_hit (η R r p : ℝ) (hη : η ≤ 1) (hr : 0 < r) (hp : 0 ≤ p)
    (hb : ∀ e : ℝ, 0 < e → e < r → p ≤ annulusRatio η R r e) : p=0 := by
  have he : ∀ᶠ e in 𝓝[>] (0:ℝ), p ≤ annulusRatio η R r e := by
    have hpos : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
    have hlt : ∀ᶠ e in 𝓝[>] (0:ℝ), e < r := nhdsWithin_le_nhds (Iio_mem_nhds hr)
    filter_upwards [hpos,hlt] with e hpos hlt
    exact hb e hpos hlt
  exact le_antisymm (ge_of_tendsto (no_hit_limit η R r hη) he) hp

end RadialBarrier

theorem OMA.solution : type_of% @OMA.S_mo_184975.main :=
  ⟨fun η r hr hr' => ⟨RadialBarrier.barrier_derivative η r hr hr',
      RadialBarrier.slope_derivative η r hr hr',RadialBarrier.slope_negative η r hr hr'⟩,
    RadialBarrier.generator,RadialBarrier.bound_between,RadialBarrier.no_hit_limit,
    RadialBarrier.hits_limit,RadialBarrier.ratio_limit,RadialBarrier.ratio_elliptic,
    RadialBarrier.no_hit⟩
