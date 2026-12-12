import OMAStatements.S_arxiv_2205_12582
import Mathlib

open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace OMA.S_arxiv_2205_12582

private lemma inner_basis_eq {n : ℕ} (i : Fin (n + 1)) (x : Ambient n) :
    ⟪basis (n := n) i, x⟫ = x i := by
  simp [basis, EuclideanSpace.inner_single_left]

private lemma inner_x_basis_eq {n : ℕ} (i : Fin (n + 1)) (x : Ambient n) :
    ⟪x, basis (n := n) i⟫ = x i := by
  rw [real_inner_comm, inner_basis_eq]

private lemma norm_basis_eq_one {n : ℕ} (i : Fin (n + 1)) :
    ‖basis (n := n) i‖ = 1 := by
  simp [basis]

private def diskEmbed (v : EuclideanSpace ℝ (Fin 2)) : Ambient 2 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![v 0, v 1, (1 : ℝ)]

private lemma diskEmbed_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : diskEmbed v 0 = v 0 := rfl
private lemma diskEmbed_apply_one (v : EuclideanSpace ℝ (Fin 2)) : diskEmbed v 1 = v 1 := rfl
private lemma diskEmbed_apply_two (v : EuclideanSpace ℝ (Fin 2)) : diskEmbed v 2 = 1 := rfl

private lemma diskEmbed_isometry : Isometry diskEmbed := by
  rw [isometry_iff_dist_eq]
  intro u v
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  change ∑ x : Fin 3, dist (diskEmbed u x) (diskEmbed v x) ^ 2 =
    ∑ x : Fin 2, dist (u x) (v x) ^ 2
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, diskEmbed_apply_zero, diskEmbed_apply_one,
    diskEmbed_apply_two, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]

private def diskLevel (x : Ambient 2) : ℝ := ⟪basis (n := 2) 2, x⟫ - 1

private def diskCut (x : Ambient 2) : ℝ :=
  1 - (⟪basis (n := 2) 0, x⟫ ^ 2 + ⟪basis (n := 2) 1, x⟫ ^ 2)

private lemma hasGradientAt_diskLevel (x : Ambient 2) :
    HasGradientAt diskLevel (basis (n := 2) 2) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact ((innerSL ℝ (basis (n := 2) 2)).hasFDerivAt.sub_const 1)

private lemma gradient_diskLevel (x : Ambient 2) :
    gradient diskLevel x = basis (n := 2) 2 :=
  (hasGradientAt_diskLevel x).gradient

private lemma hasGradientAt_diskCut (x : Ambient 2) :
    HasGradientAt diskCut ((-(2 * x 0)) • basis (n := 2) 0 + (-(2 * x 1)) • basis (n := 2) 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun y : Ambient 2 => ⟪basis (n := 2) 0, y⟫ ^ 2)
      ((2 * x 0) • innerSL ℝ (basis (n := 2) 0)) x := by
    have hp := (innerSL ℝ (basis (n := 2) 0)).hasFDerivAt (x := x) |>.pow 2
    simpa [inner_basis_eq, pow_one, Nat.cast_ofNat] using hp
  have h1 : HasFDerivAt (fun y : Ambient 2 => ⟪basis (n := 2) 1, y⟫ ^ 2)
      ((2 * x 1) • innerSL ℝ (basis (n := 2) 1)) x := by
    have hp := (innerSL ℝ (basis (n := 2) 1)).hasFDerivAt (x := x) |>.pow 2
    simpa [inner_basis_eq, pow_one, Nat.cast_ofNat] using hp
  have hsub := (hasFDerivAt_const (1 : ℝ) x).sub (h0.add h1)
  have hsub' : HasFDerivAt diskCut
      (0 - ((2 * x 0) • innerSL ℝ (basis (n := 2) 0) + (2 * x 1) • innerSL ℝ (basis (n := 2) 1))) x :=
    hsub
  have heq : (InnerProductSpace.toDual ℝ (Ambient 2))
      ((-(2 * x 0)) • basis (n := 2) 0 + (-(2 * x 1)) • basis (n := 2) 1) =
      0 - ((2 * x 0) • innerSL ℝ (basis (n := 2) 0) + (2 * x 1) • innerSL ℝ (basis (n := 2) 1)) := by
    ext y
    simp
    ring
  rwa [heq]

private lemma gradient_diskCut (x : Ambient 2) :
    gradient diskCut x = (-(2 * x 0)) • basis (n := 2) 0 + (-(2 * x 1)) • basis (n := 2) 1 :=
  (hasGradientAt_diskCut x).gradient

private lemma disk_carrier_eq :
    {x ∈ {x : Ambient 2 | 0 < height (n := 2) x} | diskLevel x = 0 ∧ 0 ≤ diskCut x} =
      diskEmbed '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨-, hlev, hcut⟩
    have hx2 : x 2 = 1 := by
      simp only [diskLevel, inner_basis_eq] at hlev
      linarith
    have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
      simp only [diskCut, inner_basis_eq] at hcut
      linarith
    let v : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 0, x 1]
    refine ⟨v, ?_, ?_⟩
    · rw [← sq_le_one_iff₀ (norm_nonneg v)]
      rw [EuclideanSpace.norm_sq_eq]
      simpa [v, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
    · ext i
      fin_cases i
      · rfl
      · rfl
      · exact hx2.symm
  · rintro ⟨v, hv, rfl⟩
    have hsq : v 0 ^ 2 + v 1 ^ 2 ≤ 1 := by
      have h1 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1
    refine ⟨?_, ?_, ?_⟩
    · change (0 : ℝ) < 1; norm_num
    · simp only [diskLevel, inner_basis_eq, diskEmbed_apply_two]; norm_num
    · simp only [diskCut, inner_basis_eq, diskEmbed_apply_zero, diskEmbed_apply_one]; linarith

private def diskSurface : Surface 2 where
  neighborhood := {x : Ambient 2 | 0 < height (n := 2) x}
  open_neighborhood := isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last 2)).continuous
  positive_height := fun _ hx => hx
  level := diskLevel
  cut := diskCut
  smooth_level := ((innerSL ℝ (basis (n := 2) 2)).contDiff.sub contDiff_const).contDiffOn
  smooth_cut :=
    (contDiff_const.sub (((innerSL ℝ (basis (n := 2) 0)).contDiff.pow 2).add
      ((innerSL ℝ (basis (n := 2) 1)).contDiff.pow 2))).contDiffOn
  regular_level := fun x _ _ => by
    rw [gradient_diskLevel]
    intro h
    have h2 : (basis (n := 2) 2) 2 = (0 : Ambient 2) 2 := congrArg (fun v : Ambient 2 => v 2) h
    simp [basis] at h2
  regular_boundary := fun x _ _ hcut a b hab => by
    rw [gradient_diskLevel, gradient_diskCut] at hab
    have h2 := congrArg (fun v : Ambient 2 => v 2) hab
    have h0 := congrArg (fun v : Ambient 2 => v 0) hab
    have h1 := congrArg (fun v : Ambient 2 => v 1) hab
    simp [basis] at h2 h0 h1
    have ha : a = 0 := h2
    subst ha
    have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      simp only [diskCut, inner_basis_eq] at hcut
      linarith
    rcases h0 with rfl | hx0
    · exact ⟨rfl, rfl⟩
    · rcases h1 with rfl | hx1
      · exact ⟨rfl, rfl⟩
      · rw [hx0, hx1] at hsq
        norm_num at hsq
  compact_surface := by
    rw [disk_carrier_eq]
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image diskEmbed_isometry.continuous

private lemma diskSurface_normal (x : Ambient 2) :
    normal diskSurface x = basis (n := 2) 2 := by
  simp [normal, diskSurface, gradient_diskLevel, norm_basis_eq_one]

private lemma diskSurface_mean (x : Ambient 2) :
    mean diskSurface x = -1 := by
  have hfn : normal diskSurface = fun _ => basis (n := 2) 2 := funext diskSurface_normal
  simp [mean, hfn, height, basis]

private lemma diskSurface_area_eq :
    area diskSurface = μHE[2].restrict (carrier diskSurface) := by
  have hmeas : MeasurableSet (carrier diskSurface) :=
    diskSurface.compact_surface.isClosed.measurableSet
  ext s hs
  rw [area, Measure.restrict_apply hs, Measure.restrict_apply hs,
    withDensity_apply _ (hs.inter hmeas)]
  have hcongr : ∀ x ∈ s ∩ carrier diskSurface, density 2 x = 1 := by
    intro x hx
    have hlev : diskLevel x = 0 := hx.2.2.1
    have hx2 : height (n := 2) x = 1 := by
      simp only [diskLevel, inner_basis_eq] at hlev
      change x 2 = 1
      linarith
    simp [density, hx2]
  rw [setLIntegral_congr_fun (hs.inter hmeas) hcongr]
  simp

private lemma diskSurface_area_pos_and_lt_top :
    0 < area diskSurface Set.univ ∧ area diskSurface Set.univ < ⊤ := by
  rw [diskSurface_area_eq, Measure.restrict_apply_univ]
  have hcar : carrier diskSurface = diskEmbed '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    disk_carrier_eq
  rw [hcar, diskEmbed_isometry.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact ⟨lt_of_lt_of_le (Metric.measure_ball_pos volume 0 zero_lt_one)
    (measure_mono Metric.ball_subset_closedBall), measure_closedBall_lt_top⟩

private def testFun (K : ℝ) (x : Ambient 2) : ℝ := 1 + K * diskLevel x

private lemma testFun_smooth (K : ℝ) :
    ContDiffOn ℝ ⊤ (testFun K) diskSurface.neighborhood :=
  (contDiff_const.add (contDiff_const.mul
    ((innerSL ℝ (basis (n := 2) 2)).contDiff.sub contDiff_const))).contDiffOn

private lemma testFun_eq_one_on_carrier (K : ℝ) {x : Ambient 2} (hx : x ∈ carrier diskSurface) :
    testFun K x = 1 := by
  have hlev : diskLevel x = 0 := hx.2.1
  simp [testFun, hlev]

private lemma hasFDerivAt_testFun (K : ℝ) (x : Ambient 2) :
    HasFDerivAt (testFun K) (innerSL ℝ (K • basis (n := 2) 2)) x := by
  have h : HasFDerivAt (testFun K) (0 + K • innerSL ℝ (basis (n := 2) 2)) x :=
    (hasFDerivAt_const (1 : ℝ) x).add
      (((innerSL ℝ (basis (n := 2) 2)).hasFDerivAt (x := x) |>.sub_const 1).const_mul K)
  have heq : innerSL ℝ (K • basis (n := 2) 2) = 0 + K • innerSL ℝ (basis (n := 2) 2) := by
    ext y
    simp
  rwa [heq]

private lemma fderiv_testFun_basis (K : ℝ) (x : Ambient 2) :
    fderiv ℝ (testFun K) x (basis (n := 2) 2) = K := by
  rw [(hasFDerivAt_testFun K x).fderiv]
  simp [basis]

private lemma gradient_testFun (K : ℝ) (x : Ambient 2) :
    gradient (testFun K) x = K • basis (n := 2) 2 :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_testFun K x)).gradient

private theorem w_disproof : ¬ Conjecture := by
  intro hConj
  obtain ⟨C, hC, hIneq⟩ := hConj 2 le_rfl
  have ⟨harea_pos, harea_lt⟩ := diskSurface_area_pos_and_lt_top
  have : IsFiniteMeasure (area diskSurface) := ⟨harea_lt⟩
  have ha_pos : 0 < (area diskSurface Set.univ).toReal :=
    ENNReal.toReal_pos harea_pos.ne' harea_lt.ne
  set B : ℝ := ∫ x, (1 : ℝ) ∂boundaryArea diskSurface
  set K : ℝ := max 2 (2 * (|B| + 1) / (area diskSurface Set.univ).toReal)
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK_bound : 2 * (|B| + 1) / (area diskSurface Set.univ).toReal ≤ K := le_max_right _ _
  have hineq := hIneq diskSurface (testFun K) (testFun_smooth K) (fun x hx => by
    rw [testFun_eq_one_on_carrier K hx]; norm_num)
  have hrhs_nonneg : 0 ≤ C * (∫ x, (testFun K x) ^ ((2 : ℝ) / ((2 : ℝ) - 1)) ∂area diskSurface) ^
      (((2 : ℝ) - 1) / (2 : ℝ)) := by
    refine mul_nonneg hC.le (Real.rpow_nonneg ?_ _)
    refine integral_nonneg_of_ae ?_
    have hmeas_car : MeasurableSet (carrier diskSurface) :=
      diskSurface.compact_surface.isClosed.measurableSet
    have hae : ∀ᵐ x ∂area diskSurface, x ∈ carrier diskSurface := by
      rw [diskSurface_area_eq]
      exact ae_restrict_mem hmeas_car
    filter_upwards [hae] with x hx
    rw [testFun_eq_one_on_carrier K hx]
    positivity
  have hmeas_bdy : MeasurableSet (boundary diskSurface) := by
    have h1 : boundary diskSurface = carrier diskSurface ∩ {x : Ambient 2 | diskCut x = 0} := by
      ext x
      simp only [boundary, carrier, diskSurface, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hn, hl, hc⟩; exact ⟨⟨hn, hl, le_of_eq hc.symm⟩, hc⟩
      · rintro ⟨⟨hn, hl, -⟩, hc⟩; exact ⟨hn, hl, hc⟩
    rw [h1]
    have hcont_cut : Continuous diskCut := by unfold diskCut; fun_prop
    exact diskSurface.compact_surface.isClosed.measurableSet.inter
      (isClosed_eq hcont_cut continuous_const).measurableSet
  have hbdy_eq : ∫ x, testFun K x ∂boundaryArea diskSurface = B := by
    rw [boundaryArea]
    refine setIntegral_congr_fun hmeas_bdy (fun x hx => ?_)
    have hlev : diskLevel x = 0 := hx.2.1
    simp [testFun, hlev]
  have hmeas_car : MeasurableSet (carrier diskSurface) :=
    diskSurface.compact_surface.isClosed.measurableSet
  have hae_car : ∀ᵐ x ∂area diskSurface, x ∈ carrier diskSurface := by
    rw [diskSurface_area_eq]
    exact ae_restrict_mem hmeas_car
  have hint_eq :
      (fun x => radial (n := 2) x * Real.sqrt ((testFun K x) ^ 2 * (mean diskSurface x) ^ 2 +
          (tangentGradSize diskSurface (testFun K) x) ^ 2) -
        normalDerivative diskSurface (testFun K) x) =ᵐ[area diskSurface]
      (fun x => (2 - K) * ((‖x‖ ^ 2 + 1) / 2) - 1) := by
    filter_upwards [hae_car] with x hx
    have hlev : diskLevel x = 0 := hx.2.1
    have hx2 : height (n := 2) x = 1 := by
      simp only [diskLevel, inner_basis_eq] at hlev
      change x 2 = 1
      linarith
    have hf1 : testFun K x = 1 := testFun_eq_one_on_carrier K hx
    have hrad : radial (n := 2) x = (‖x‖ ^ 2 + 1) / 2 := by
      simp [radial, hx2]
    have htgs : tangentGradSize diskSurface (testFun K) x = 0 := by
      simp [tangentGradSize, diskSurface_normal, gradient_testFun, inner_smul_left, basis]
    have hnd : normalDerivative diskSurface (testFun K) x =
        ((‖x‖ ^ 2 + 1) / 2) * K + 1 - (‖x‖ ^ 2 + 1) / 2 := by
      simp only [normalDerivative, hx2, hrad, diskSurface_normal, fderiv_testFun_basis, hf1,
        inner_x_basis_eq]
      have hx2' : x 2 = 1 := hx2
      have hb2 : height (n := 2) (basis (n := 2) 2) = 1 := by simp [height, basis]
      rw [hx2', hb2]
      ring
    rw [hf1, diskSurface_mean, htgs, hrad, hnd]
    norm_num
    ring
  have hint_integrable :
      Integrable (fun x : Ambient 2 => (2 - K) * ((‖x‖ ^ 2 + 1) / 2) - 1) (area diskSurface) := by
    have hcont : Continuous (fun x : Ambient 2 => (2 - K) * ((‖x‖ ^ 2 + 1) / 2) - 1) := by
      fun_prop
    obtain ⟨M, hM⟩ := diskSurface.compact_surface.exists_bound_of_continuousOn hcont.continuousOn
    refine Integrable.of_bound hcont.aestronglyMeasurable M ?_
    filter_upwards [hae_car] with x hx
    exact hM x hx
  have hint_le :
      ∫ x, (radial (n := 2) x * Real.sqrt ((testFun K x) ^ 2 * (mean diskSurface x) ^ 2 +
          (tangentGradSize diskSurface (testFun K) x) ^ 2) -
        normalDerivative diskSurface (testFun K) x) ∂area diskSurface ≤
      (-K / 2) * (area diskSurface Set.univ).toReal := by
    rw [integral_congr_ae hint_eq]
    calc ∫ x, ((2 - K) * ((‖x‖ ^ 2 + 1) / 2) - 1) ∂area diskSurface
        ≤ ∫ _x, (-K / 2) ∂area diskSurface := by
          refine integral_mono hint_integrable (integrable_const (-K / 2)) (fun x => ?_)
          have hnn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
          nlinarith
      _ = (-K / 2) * (area diskSurface Set.univ).toReal := by
          simp [integral_const, Measure.real, mul_comm]
  have hlhs_lt : lhs diskSurface (testFun K) < 0 := by
    rw [lhs, hbdy_eq]
    have hKa : 2 * (|B| + 1) ≤ K * (area diskSurface Set.univ).toReal :=
      (div_le_iff₀ ha_pos).mp hK_bound
    have hB : B ≤ |B| := le_abs_self B
    linarith
  linarith

end OMA.S_arxiv_2205_12582

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_12582.main) :=
  OMA.S_arxiv_2205_12582.w_disproof
