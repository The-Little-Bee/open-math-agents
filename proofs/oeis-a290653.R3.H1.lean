import OMAReductions.R_oeis_a290653_R3

-- Credit: @faddat
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a290653.R2.H1.lean (via LTS Wiki)
-- Credit: @The-Little-Bee (height graphs with Codex), @queelius (alignment and change of coordinates)
-- Source: https://oeis.org/A290653 and https://github.com/lefttosolve2/open-math-agents/pull/203778

/-!
The small-order range in @gearashi's R3. From the common
geometric encoding, one direction alone rules out two through nine tiles.
For ten tiles the three directions cannot satisfy every tile equation.
-/

-- Alignment
/-! Geometry excerpt by @queelius from Left to Solve PR #203778 (Apache-2.0).
https://raw.githubusercontent.com/lefttosolve2/open-math-agents/3a3daf2756eafad78bb455736cba5661c9bca6f9/proofs/oeis-a290653.lean
Git blob f0a9e365a9ff6a817b2a78fec97cf53d13d9924e. Original lines 511–1670, 2845–2863, 5151–5287.
Only the alignment proof, oblique data and coordinate change are retained.
The namespace around the data was restored. The downstream counting proof is independent.
-/

namespace OMA.P_oeis_a290653_Part2

open Set OMA.S_oeis_a290653

/-- Counterclockwise 60-degree rotation on the Euclidean plane. -/
noncomputable def R60 : Plane →ₗ[ℝ] Plane where
  toFun x := WithLp.toLp 2
    ![(1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2) * x 1,
      (Real.sqrt 3 / 2) * x 0 + (1 / 2 : ℝ) * x 1]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring

lemma R60_apply_0 (x : Plane) :
    R60 x 0 = (1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2) * x 1 := rfl

lemma R60_apply_1 (x : Plane) :
    R60 x 1 = (Real.sqrt 3 / 2) * x 0 + (1 / 2 : ℝ) * x 1 := rfl

lemma R60_sq (x : Plane) : R60 (R60 x) = R60 x - x := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i
  · change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * x 0 - Real.sqrt 3 / 2 * x 1) -
      Real.sqrt 3 / 2 * (Real.sqrt 3 / 2 * x 0 + (1 / 2 : ℝ) * x 1) =
      ((1 / 2 : ℝ) * x 0 - Real.sqrt 3 / 2 * x 1) - x 0
    linear_combination -(1 / 4 : ℝ) * x 0 * hsq
  · change Real.sqrt 3 / 2 * ((1 / 2 : ℝ) * x 0 - Real.sqrt 3 / 2 * x 1) +
      (1 / 2 : ℝ) * (Real.sqrt 3 / 2 * x 0 + (1 / 2 : ℝ) * x 1) =
      (Real.sqrt 3 / 2 * x 0 + (1 / 2 : ℝ) * x 1) - x 1
    linear_combination -(1 / 4 : ℝ) * x 1 * hsq

lemma R60_cube (x : Plane) : R60 (R60 (R60 x)) = -x := by
  rw [R60_sq (R60 x), R60_sq]
  abel

lemma R60_six (x : Plane) : R60^[6] x = x := by
  change R60 (R60 (R60 (R60 (R60 (R60 x))))) = x
  rw [R60_cube (R60 (R60 (R60 x))), R60_cube, neg_neg]

noncomputable def R60Inv : Plane →ₗ[ℝ] Plane := LinearMap.id - R60

lemma R60_comp_inv (x : Plane) : R60 (R60Inv x) = x := by
  change R60 (x - R60 x) = x
  rw [map_sub, R60_sq]; abel

lemma R60Inv_comp (x : Plane) : R60Inv (R60 x) = x := by
  change R60 x - R60 (R60 x) = x
  rw [R60_sq]; abel

lemma R60Inv_cube (x : Plane) : R60Inv (R60Inv (R60Inv x)) = -x := by
  have h2 : R60 (R60 (R60 (R60Inv (R60Inv (R60Inv x))))) = x := by
    rw [R60_comp_inv, R60_comp_inv, R60_comp_inv]
  rw [R60_cube] at h2
  exact neg_eq_iff_eq_neg.mp h2

lemma norm_sq_plane (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

lemma inner_plane (x y : Plane) : @inner ℝ Plane _ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

lemma R60_norm_sq (x : Plane) : ‖R60 x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [norm_sq_plane, norm_sq_plane, R60_apply_0, R60_apply_1]
  linear_combination (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) * hsq

lemma R60_norm (x : Plane) : ‖R60 x‖ = ‖x‖ := by
  have h := R60_norm_sq x
  have h1 : 0 ≤ ‖R60 x‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith

lemma R60Inv_norm (x : Plane) : ‖R60Inv x‖ = ‖x‖ := by
  have h := R60_norm (R60Inv x)
  rw [R60_comp_inv] at h
  exact h.symm

lemma R60_inner_self (x : Plane) : @inner ℝ Plane _ (R60 x) x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [inner_plane, norm_sq_plane, R60_apply_0, R60_apply_1]
  ring

lemma R60_det (u : Plane) : u 0 * R60 u 1 - u 1 * R60 u 0 = (Real.sqrt 3 / 2) * ‖u‖ ^ 2 := by
  rw [norm_sq_plane, R60_apply_0, R60_apply_1]
  ring

/-- Given a unit vector u, express any vector w uniquely in the basis {u, R60 u}. -/
noncomputable def basisCoords (u w : Plane) : ℝ × ℝ :=
  ((2 / Real.sqrt 3) * (w 0 * R60 u 1 - w 1 * R60 u 0),
   (2 / Real.sqrt 3) * (u 0 * w 1 - u 1 * w 0))

lemma basisCoords_eq (u w : Plane) (hu : ‖u‖ = 1) :
    w = (basisCoords u w).1 • u + (basisCoords u w).2 • R60 u := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := norm_sq_plane u; rw [hu] at this; linarith
  have hdet : u 0 * R60 u 1 - u 1 * R60 u 0 = Real.sqrt 3 / 2 := by
    rw [R60_det, hu]; ring
  ext i; fin_cases i
  · change w 0 = (basisCoords u w).1 * u 0 + (basisCoords u w).2 * R60 u 0
    simp only [basisCoords]
    field_simp
    linear_combination -2 * w 0 * hdet
  · change w 1 = (basisCoords u w).1 * u 1 + (basisCoords u w).2 * R60 u 1
    simp only [basisCoords]
    field_simp
    linear_combination -2 * w 1 * hdet

lemma basisCoords_unique (u : Plane) (hu : ‖u‖ = 1) (a b : ℝ) :
    basisCoords u (a • u + b • R60 u) = (a, b) := by
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  have hdet : u 0 * R60 u 1 - u 1 * R60 u 0 = Real.sqrt 3 / 2 := by
    rw [R60_det, hu]; ring
  apply Prod.ext <;> simp only [basisCoords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · have : (a * u 0 + b * R60 u 0) * R60 u 1 - (a * u 1 + b * R60 u 1) * R60 u 0 =
        a * (Real.sqrt 3 / 2) := by linear_combination a * hdet
    rw [this]; field_simp
  · have : u 0 * (a * u 1 + b * R60 u 1) - u 1 * (a * u 0 + b * R60 u 0) =
        b * (Real.sqrt 3 / 2) := by linear_combination b * hdet
    rw [this]; field_simp

lemma basisCoords_add (u w₁ w₂ : Plane) :
    basisCoords u (w₁ + w₂) =
      ((basisCoords u w₁).1 + (basisCoords u w₂).1,
       (basisCoords u w₁).2 + (basisCoords u w₂).2) := by
  apply Prod.ext <;> simp only [basisCoords, PiLp.add_apply] <;> ring

lemma basisCoords_smul (u w : Plane) (t : ℝ) :
    basisCoords u (t • w) = (t * (basisCoords u w).1, t * (basisCoords u w).2) := by
  apply Prod.ext <;> simp only [basisCoords, PiLp.smul_apply, smul_eq_mul] <;> ring

lemma continuous_basisCoords (u : Plane) : Continuous (basisCoords u) := by
  unfold basisCoords
  refine Continuous.prodMk ?_ ?_
  · fun_prop
  · fun_prop

/-- Every equilateral triangle has a positively oriented unit-vector frame. -/
lemma equilateral_oriented {s : ℝ} {T : Set Plane} (hT : IsEquilateralTriangle s T) :
    ∃ (p u : Plane), ‖u‖ = 1 ∧ T = convexHull ℝ {p, p + s • u, p + s • R60 u} := by
  obtain ⟨hs, p, q, r, hpq, hqr, hrp, rfl⟩ := hT
  have hs0 : s ≠ 0 := hs.ne'
  let u : Plane := (1 / s) • (q - p)
  let w : Plane := (1 / s) • (r - p)
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, one_div, abs_inv, abs_of_pos hs]
    rw [← dist_eq_norm, dist_comm, hpq, inv_mul_cancel₀ hs0]
  have hw : ‖w‖ = 1 := by
    simp only [w, norm_smul, Real.norm_eq_abs, one_div, abs_inv, abs_of_pos hs]
    rw [← dist_eq_norm, hrp, inv_mul_cancel₀ hs0]
  have hwu : ‖w - u‖ = 1 := by
    have heq : w - u = (1 / s) • (r - q) := by simp only [u, w]; rw [← smul_sub]; congr 1; abel
    rw [heq, norm_smul, Real.norm_eq_abs, one_div, abs_inv, abs_of_pos hs, ← dist_eq_norm,
      dist_comm, hqr, inv_mul_cancel₀ hs0]
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := norm_sq_plane u; rw [hu] at this; linarith
  have hw2 : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    have := norm_sq_plane w; rw [hw] at this; linarith
  have hwu2 : (w 0 - u 0) ^ 2 + (w 1 - u 1) ^ 2 = 1 := by
    have := norm_sq_plane (w - u); rw [hwu] at this
    simpa [PiLp.sub_apply] using this.symm
  have hdot : u 0 * w 0 + u 1 * w 1 = 1 / 2 := by linarith
  have hcross_sq : (u 0 * w 1 - u 1 * w 0) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * hu2 + hw2 - (u 0 * w 0 + u 1 * w 1 + 1 / 2) * hdot - (1 / 4) * hsq
  have hcross := sq_eq_sq_iff_eq_or_eq_neg.mp hcross_sq
  have hq : q = p + s • u := by
    simp only [u, smul_smul, mul_one_div_cancel hs0, one_smul]; abel
  have hr : r = p + s • w := by
    simp only [w, smul_smul, mul_one_div_cancel hs0, one_smul]; abel
  rcases hcross with hc | hc
  · have hw_eq : w = R60 u := by
      ext i; fin_cases i
      · change w 0 = R60 u 0; rw [R60_apply_0]
        linear_combination u 0 * hdot - u 1 * hc - w 0 * hu2
      · change w 1 = R60 u 1; rw [R60_apply_1]
        linear_combination u 1 * hdot + u 0 * hc - w 1 * hu2
    refine ⟨p, u, hu, ?_⟩
    rw [hq, hr, hw_eq]
  · have hw_eq : w = R60Inv u := by
      ext i; fin_cases i
      · change w 0 = u 0 - R60 u 0
        rw [R60_apply_0]
        linear_combination u 0 * hdot - u 1 * hc - w 0 * hu2
      · change w 1 = u 1 - R60 u 1
        rw [R60_apply_1]
        linear_combination u 1 * hdot + u 0 * hc - w 1 * hu2
    refine ⟨p, w, hw, ?_⟩
    have hR60w : R60 w = u := by rw [hw_eq, R60_comp_inv]
    rw [hq, hr, hR60w]
    congr 1; ext x; simp; tauto

/-- Coordinate characterization of a positively oriented equilateral triangle and its interior. -/
lemma hull_eq_coords (p u : Plane) (hu : ‖u‖ = 1) (s : ℝ) (hs : 0 < s) :
    convexHull ℝ {p, p + s • u, p + s • R60 u} =
      {x : Plane | 0 ≤ (basisCoords u (x - p)).1 ∧ 0 ≤ (basisCoords u (x - p)).2 ∧
        (basisCoords u (x - p)).1 + (basisCoords u (x - p)).2 ≤ s} := by
  let S := {x : Plane | 0 ≤ (basisCoords u (x - p)).1 ∧ 0 ≤ (basisCoords u (x - p)).2 ∧
        (basisCoords u (x - p)).1 + (basisCoords u (x - p)).2 ≤ s}
  apply Set.Subset.antisymm
  · apply convexHull_min
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · have : x - x = (0 : ℝ) • u + (0 : ℝ) • R60 u := by simp
        simp only [S, Set.mem_setOf_eq, this, basisCoords_unique u hu]; exact ⟨le_rfl, le_rfl, by linarith⟩
      · have : p + s • u - p = s • u + (0 : ℝ) • R60 u := by simp
        simp only [S, Set.mem_setOf_eq, this, basisCoords_unique u hu]; exact ⟨hs.le, le_rfl, by linarith⟩
      · have : p + s • R60 u - p = (0 : ℝ) • u + s • R60 u := by simp
        simp only [S, Set.mem_setOf_eq, this, basisCoords_unique u hu]; exact ⟨le_rfl, hs.le, by linarith⟩
    · intro x hx y hy a b ha hb hab
      simp only [S, Set.mem_setOf_eq] at hx hy ⊢
      have hsub : a • x + b • y - p = a • (x - p) + b • (y - p) := by
        calc a • x + b • y - p = a • x + b • y - (a + b) • p := by rw [hab, one_smul]
        _ = a • (x - p) + b • (y - p) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hsub, basisCoords_add, basisCoords_smul, basisCoords_smul]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · intro x hx
    simp only [S, Set.mem_setOf_eq] at hx
    obtain ⟨h1, h2, h12⟩ := hx
    let α := (basisCoords u (x - p)).1
    let β := (basisCoords u (x - p)).2
    let w : Fin 3 → ℝ := ![(s - α - β) / s, α / s, β / s]
    let q : Fin 3 → Plane := ![p, p + s • u, p + s • R60 u]
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _; fin_cases i <;> simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact div_nonneg (by linarith) hs.le
      · exact div_nonneg h1 hs.le
      · exact div_nonneg h2 hs.le
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
      simp [Fin.sum_univ_three, w]; field_simp [hs.ne']; ring
    have hq : ∀ i ∈ (Finset.univ : Finset (Fin 3)), q i ∈ convexHull ℝ {p, p + s • u, p + s • R60 u} := by
      intro i _; apply subset_convexHull; fin_cases i <;> simp [q]
    have hmem := (convex_convexHull ℝ _).sum_mem hw hsum hq
    have heq : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i • q i = x := by
      have hx_rep := basisCoords_eq u (x - p) hu
      have hx' : x = p + α • u + β • R60 u := by
        calc x = p + (x - p) := by abel
        _ = p + (α • u + β • R60 u) := by rw [← hx_rep]
        _ = p + α • u + β • R60 u := by abel
      rw [Fin.sum_univ_three]
      simp [w, q, smul_add, smul_smul]
      have hs0 : s ≠ 0 := hs.ne'
      have h1' : (s - α - β) / s + α / s + β / s = 1 := by field_simp; ring
      have h2' : α / s * s = α := div_mul_cancel₀ α hs0
      have h3' : β / s * s = β := div_mul_cancel₀ β hs0
      rw [h2', h3', hx']
      calc ((s - α - β) / s) • p + ((α / s) • p + α • u) + ((β / s) • p + β • R60 u)
          = ((s - α - β) / s + α / s + β / s) • p + α • u + β • R60 u := by
            rw [add_smul, add_smul]; abel
      _ = p + α • u + β • R60 u := by rw [h1', one_smul]
    rwa [heq] at hmem

lemma mem_interior_hull_iff (p u : Plane) (hu : ‖u‖ = 1) (s : ℝ) (hs : 0 < s) (x : Plane) :
    x ∈ interior (convexHull ℝ {p, p + s • u, p + s • R60 u}) ↔
      0 < (basisCoords u (x - p)).1 ∧ 0 < (basisCoords u (x - p)).2 ∧
      (basisCoords u (x - p)).1 + (basisCoords u (x - p)).2 < s := by
  rw [hull_eq_coords p u hu s hs]
  let U := {x : Plane | 0 < (basisCoords u (x - p)).1 ∧ 0 < (basisCoords u (x - p)).2 ∧
        (basisCoords u (x - p)).1 + (basisCoords u (x - p)).2 < s}
  have hU_open : IsOpen U := by
    have hc : Continuous (fun x : Plane => basisCoords u (x - p)) :=
      (continuous_basisCoords u).comp (continuous_id.sub continuous_const)
    have h1 : IsOpen {x : Plane | 0 < (basisCoords u (x - p)).1} :=
      isOpen_lt continuous_const (continuous_fst.comp hc)
    have h2 : IsOpen {x : Plane | 0 < (basisCoords u (x - p)).2} :=
      isOpen_lt continuous_const (continuous_snd.comp hc)
    have h3 : IsOpen {x : Plane | (basisCoords u (x - p)).1 + (basisCoords u (x - p)).2 < s} :=
      isOpen_lt ((continuous_fst.comp hc).add (continuous_snd.comp hc)) continuous_const
    exact h1.inter (h2.inter h3)
  constructor
  · intro hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    set α := (basisCoords u (x - p)).1
    set β := (basisCoords u (x - p)).2
    have hx_mem : x ∈ {y : Plane | 0 ≤ (basisCoords u (y - p)).1 ∧ 0 ≤ (basisCoords u (y - p)).2 ∧
        (basisCoords u (y - p)).1 + (basisCoords u (y - p)).2 ≤ s} :=
      hball (Metric.mem_ball_self hε)
    have h1 : 0 < α := by
      by_contra hle; push_neg at hle
      have hα : α = 0 := le_antisymm hle hx_mem.1
      let y := x + (-(ε / 2)) • u
      have hy_dist : dist y x < ε := by
        have hsub : y - x = (-(ε / 2)) • u := by simp [y]
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε), hu, mul_one]
        linarith
      have hy_mem := hball hy_dist
      have hy_sub : y - p = (x - p) + (-(ε / 2)) • u := by simp [y]; abel
      have hbc : basisCoords u (y - p) = (α - ε / 2, β) := by
        rw [hy_sub, basisCoords_add]
        have hu1 : (-(ε / 2)) • u = (-(ε / 2)) • u + (0 : ℝ) • R60 u := by simp
        rw [hu1, basisCoords_unique u hu]; ext <;> dsimp [α, β] <;> ring
      have hy1 : 0 ≤ (basisCoords u (y - p)).1 := hy_mem.1
      rw [hbc] at hy1; dsimp at hy1; linarith
    have h2 : 0 < β := by
      by_contra hle; push_neg at hle
      have hβ : β = 0 := le_antisymm hle hx_mem.2.1
      let y := x + (-(ε / 2)) • R60 u
      have hy_dist : dist y x < ε := by
        have hsub : y - x = (-(ε / 2)) • R60 u := by simp [y]
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε), R60_norm, hu, mul_one]
        linarith
      have hy_mem := hball hy_dist
      have hy_sub : y - p = (x - p) + (-(ε / 2)) • R60 u := by simp [y]; abel
      have hbc : basisCoords u (y - p) = (α, β - ε / 2) := by
        rw [hy_sub, basisCoords_add]
        have hu1 : (-(ε / 2)) • R60 u = (0 : ℝ) • u + (-(ε / 2)) • R60 u := by simp
        rw [hu1, basisCoords_unique u hu]; ext <;> dsimp [α, β] <;> ring
      have hy2 : 0 ≤ (basisCoords u (y - p)).2 := hy_mem.2.1
      rw [hbc] at hy2; dsimp at hy2; linarith
    have h3 : α + β < s := by
      by_contra hge; push_neg at hge
      have hαβ : α + β = s := le_antisymm hx_mem.2.2 hge
      let y := x + (ε / 2) • u
      have hy_dist : dist y x < ε := by
        have hsub : y - x = (ε / 2) • u := by simp [y]
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε), hu, mul_one]
        linarith
      have hy_mem := hball hy_dist
      have hy_sub : y - p = (x - p) + (ε / 2) • u := by simp [y]; abel
      have hbc : basisCoords u (y - p) = (α + ε / 2, β) := by
        rw [hy_sub, basisCoords_add]
        have hu1 : (ε / 2) • u = (ε / 2) • u + (0 : ℝ) • R60 u := by simp
        rw [hu1, basisCoords_unique u hu]; ext <;> dsimp [α, β] <;> ring
      have hy3 : (basisCoords u (y - p)).1 + (basisCoords u (y - p)).2 ≤ s := hy_mem.2.2
      rw [hbc] at hy3; dsimp at hy3; linarith
    exact ⟨h1, h2, h3⟩
  · intro hx
    have hsub : U ⊆ {y : Plane | 0 ≤ (basisCoords u (y - p)).1 ∧ 0 ≤ (basisCoords u (y - p)).2 ∧
        (basisCoords u (y - p)).1 + (basisCoords u (y - p)).2 ≤ s} := by
      intro y ⟨h1, h2, h3⟩; exact ⟨h1.le, h2.le, h3.le⟩
    exact interior_maximal hsub hU_open hx

/-- Cyclically shifting the anchor vertex of an equilateral triangle rotates its frame by 120 deg. -/
lemma triangle_shift_vertex (p u : Plane) (s : ℝ) :
    convexHull ℝ {p, p + s • u, p + s • R60 u} =
      convexHull ℝ {p + s • u, (p + s • u) + s • R60 (R60 u),
        (p + s • u) + s • R60 (R60 (R60 u))} := by
  have h1 : (p + s • u) + s • R60 (R60 u) = p + s • R60 u := by
    rw [R60_sq, smul_sub]; abel
  have h2 : (p + s • u) + s • R60 (R60 (R60 u)) = p := by
    rw [R60_cube, smul_neg]; abel
  rw [h1, h2]
  congr 1; ext x; simp; tauto

def IsAligned (uS u : Plane) : Prop :=
  ∃ k : Fin 6, u = R60^[k.val] uS

lemma isAligned_R60 {uS u : Plane} (h : IsAligned uS u) : IsAligned uS (R60 u) := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩, ?_⟩
  have hstep : R60 (R60^[k.val] uS) = R60^[k.val + 1] uS := (Function.iterate_succ_apply' R60 k.val uS).symm
  rw [hstep]
  fin_cases k <;> simp [R60_six]

lemma isAligned_R60Inv {uS u : Plane} (h : IsAligned uS u) : IsAligned uS (R60Inv u) := by
  have h5 := isAligned_R60 (isAligned_R60 (isAligned_R60 (isAligned_R60 (isAligned_R60 h))))
  have heq : R60 (R60 (R60 (R60 (R60 u)))) = R60Inv u := by
    have h6 := R60_six u
    have : R60 (R60 (R60 (R60 (R60 (R60 u))))) = u := h6
    have hinv := congrArg R60Inv this
    rwa [R60Inv_comp] at hinv
  rwa [heq] at h5

lemma isAligned_neg {uS u : Plane} (h : IsAligned uS u) : IsAligned uS (-u) := by
  have h3 := isAligned_R60 (isAligned_R60 (isAligned_R60 h))
  rwa [R60_cube] at h3

lemma isAligned_R60_iff {uS u : Plane} : IsAligned uS (R60 u) ↔ IsAligned uS u :=
  ⟨fun h => by simpa [R60Inv_comp] using isAligned_R60Inv h, isAligned_R60⟩

lemma isAligned_R60Inv_iff {uS u : Plane} : IsAligned uS (R60Inv u) ↔ IsAligned uS u :=
  ⟨fun h => by simpa [R60_comp_inv] using isAligned_R60 h, isAligned_R60Inv⟩

lemma scaled_hull_pos (pS uS p : Plane) (L s : ℝ) (hL : 0 < L) :
    convexHull ℝ {p, p + s • uS, p + s • R60 uS} =
      (fun x => (s / L) • x + (p - (s / L) • pS)) ''
        convexHull ℝ {pS, pS + L • uS, pS + L • R60 uS} := by
  let F : Plane →ᵃ[ℝ] Plane :=
    (LinearMap.lsmul ℝ Plane (s / L)).toAffineMap + AffineMap.const ℝ Plane (p - (s / L) • pS)
  have him := F.image_convexHull {pS, pS + L • uS, pS + L • R60 uS}
  simp only [Set.image_insert_eq, Set.image_singleton] at him
  change _ = F '' convexHull ℝ _
  rw [him]
  have hL0 : L ≠ 0 := hL.ne'
  have h0 : F pS = p := by simp [F]
  have h1 : F (pS + L • uS) = p + s • uS := by
    simp [F, smul_add, smul_smul, div_mul_cancel₀ s hL0]; abel
  have h2 : F (pS + L • R60 uS) = p + s • R60 uS := by
    simp [F, smul_add, smul_smul, div_mul_cancel₀ s hL0]; abel
  rw [h0, h1, h2]

lemma scaled_hull_neg (pS uS p : Plane) (L s : ℝ) (hL : 0 < L) :
    convexHull ℝ {p, p + s • (-uS), p + s • R60 (-uS)} =
      (fun x => (-(s : ℝ) / L) • x + (p + (s / L) • pS)) ''
        convexHull ℝ {pS, pS + L • uS, pS + L • R60 uS} := by
  let F : Plane →ᵃ[ℝ] Plane :=
    (LinearMap.lsmul ℝ Plane (-s / L)).toAffineMap + AffineMap.const ℝ Plane (p + (s / L) • pS)
  have him := F.image_convexHull {pS, pS + L • uS, pS + L • R60 uS}
  simp only [Set.image_insert_eq, Set.image_singleton] at him
  change _ = F '' convexHull ℝ _
  rw [him]
  have hL0 : L ≠ 0 := hL.ne'
  have h0 : F pS = p := by simp [F, neg_div, neg_smul]
  have h1 : F (pS + L • uS) = p + s • (-uS) := by
    simp [F, neg_div, smul_add, smul_smul, div_mul_cancel₀ s hL0]; abel
  have h2 : F (pS + L • R60 uS) = p + s • R60 (-uS) := by
    simp [F, neg_div, smul_add, smul_smul, div_mul_cancel₀ s hL0, map_neg]; abel
  rw [h0, h1, h2]

lemma aligned_gives_signed_scale {pS uS p u : Plane} {L : ℝ} {s : ℕ} (hL : 0 < L)
    (hal : IsAligned uS u) :
    ∃ (d : ℤ) (v : Plane), d.natAbs = s ∧
      convexHull ℝ {p, p + (s : ℝ) • u, p + (s : ℝ) • R60 u} =
        (fun x => ((d : ℝ) / L) • x + v) '' convexHull ℝ {pS, pS + L • uS, pS + L • R60 uS} := by
  obtain ⟨k, rfl⟩ := hal
  fin_cases k
  · refine ⟨(s : ℤ), p - ((s : ℝ) / L) • pS, Int.natAbs_natCast s, ?_⟩
    simpa using scaled_hull_pos pS uS p L (s : ℝ) hL
  · have hsh := triangle_shift_vertex p (R60 uS) (s : ℝ)
    have h3 : R60 (R60 (R60 uS)) = -uS := R60_cube uS
    refine ⟨-(s : ℤ), (p + (s : ℝ) • R60 uS) + ((s : ℝ) / L) • pS, by simp, ?_⟩
    change convexHull ℝ {p, p + (s : ℝ) • R60 uS, p + (s : ℝ) • R60 (R60 uS)} = _
    rw [hsh, h3]
    simpa using scaled_hull_neg pS uS (p + (s : ℝ) • R60 uS) L (s : ℝ) hL
  · have hsh1 := triangle_shift_vertex p (R60 (R60 uS)) (s : ℝ)
    have hsh2 := triangle_shift_vertex (p + (s : ℝ) • R60 (R60 uS)) (R60 (R60 (R60 (R60 uS)))) (s : ℝ)
    have h6 : R60 (R60 (R60 (R60 (R60 (R60 uS))))) = uS := R60_six uS
    set p' := (p + (s : ℝ) • R60 (R60 uS)) + (s : ℝ) • R60 (R60 (R60 (R60 uS)))
    refine ⟨(s : ℤ), p' - ((s : ℝ) / L) • pS, Int.natAbs_natCast s, ?_⟩
    change convexHull ℝ {p, p + (s : ℝ) • R60 (R60 uS), p + (s : ℝ) • R60 (R60 (R60 uS))} = _
    rw [hsh1, hsh2, h6]
    simpa [p'] using scaled_hull_pos pS uS p' L (s : ℝ) hL
  · have h3 : R60^[3] uS = -uS := R60_cube uS
    refine ⟨-(s : ℤ), p + ((s : ℝ) / L) • pS, by simp, ?_⟩
    dsimp only; rw [h3]
    simpa using scaled_hull_neg pS uS p L (s : ℝ) hL
  · have hsh := triangle_shift_vertex p (R60^[4] uS) (s : ℝ)
    have h6 : R60 (R60 (R60^[4] uS)) = uS := R60_six uS
    set p' := p + (s : ℝ) • R60^[4] uS
    refine ⟨(s : ℤ), p' - ((s : ℝ) / L) • pS, Int.natAbs_natCast s, ?_⟩
    dsimp only; rw [hsh, h6]
    exact (scaled_hull_pos pS uS p' L (s : ℝ) hL).trans (by simp [p'])
  · have hsh1 := triangle_shift_vertex p (R60^[5] uS) (s : ℝ)
    have hsh2 := triangle_shift_vertex (p + (s : ℝ) • R60^[5] uS) (R60 (R60 (R60^[5] uS))) (s : ℝ)
    have h9 : R60 (R60 (R60 (R60 (R60^[5] uS)))) = -uS := by
      change R60 (R60 (R60 (R60^[6] uS))) = -uS
      rw [R60_six, R60_cube]
    set p' := (p + (s : ℝ) • R60^[5] uS) + (s : ℝ) • R60 (R60 (R60^[5] uS))
    refine ⟨-(s : ℤ), p' + ((s : ℝ) / L) • pS, by simp, ?_⟩
    dsimp only; rw [hsh1, hsh2, h9]
    have hsc := scaled_hull_neg pS uS p' L (s : ℝ) hL
    have hcast : ((-(s : ℤ) : ℤ) : ℝ) = -(s : ℝ) := by push_cast; ring
    rw [hcast]; exact hsc

lemma unaligned_basisCoords_nonzero {uS u w : Plane} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hal : IsAligned uS u) (hun : ¬ IsAligned uS w) :
    (basisCoords u w).1 ≠ 0 ∧ (basisCoords u w).2 ≠ 0 ∧
      (basisCoords u w).1 + (basisCoords u w).2 ≠ 0 := by
  set a := (basisCoords u w).1
  set b := (basisCoords u w).2
  have hrep : w = a • u + b • R60 u := basisCoords_eq u w hu
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    have hw' : w = b • R60 u := by rw [hrep, ha, zero_smul, zero_add]
    have hb : |b| = 1 := by
      have := congrArg norm hw'; rw [hw, norm_smul, Real.norm_eq_abs, R60_norm, hu, mul_one] at this
      exact this.symm
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hb with hb1 | hb1
    · exact hun (by simpa [hw', hb1] using isAligned_R60 hal)
    · exact hun (by simpa [hw', hb1] using isAligned_neg (isAligned_R60 hal))
  · intro hb
    have hw' : w = a • u := by rw [hrep, hb, zero_smul, add_zero]
    have ha : |a| = 1 := by
      have := congrArg norm hw'; rw [hw, norm_smul, Real.norm_eq_abs, hu, mul_one] at this
      exact this.symm
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ha with ha1 | ha1
    · exact hun (by simpa [hw', ha1] using hal)
    · exact hun (by simpa [hw', ha1] using isAligned_neg hal)
  · intro hab
    have hb : b = -a := by linarith
    have hw' : w = a • R60Inv u := by
      rw [hrep, hb, neg_smul]; change a • u + -(a • R60 u) = a • (u - R60 u); rw [smul_sub]; abel
    have ha : |a| = 1 := by
      have := congrArg norm hw'; rw [hw, norm_smul, Real.norm_eq_abs, R60Inv_norm, hu, mul_one] at this
      exact this.symm
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ha with ha1 | ha1
    · exact hun (by simpa [hw', ha1] using isAligned_R60Inv hal)
    · exact hun (by simpa [hw', ha1] using isAligned_neg (isAligned_R60Inv hal))

/-- Dichotomy for an unaligned ray w starting at a point x in an aligned triangle T. -/
lemma aligned_ray_dichotomy {uS p u w x : Plane} {s : ℝ}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hs : 0 < s)
    (hal : IsAligned uS u) (hun : ¬ IsAligned uS w)
    (hx : x ∈ convexHull ℝ {p, p + s • u, p + s • R60 u}) :
    (∃ δ > 0, ∀ w' : Plane, ‖w' - w‖ < δ → ∀ t ∈ Set.Ioo (0 : ℝ) δ,
        x + t • w' ∈ interior (convexHull ℝ {p, p + s • u, p + s • R60 u})) ∨
    (∃ δ > 0, ∀ w' : Plane, ‖w' - w‖ < δ → ∀ t : ℝ, 0 < t →
        x + t • w' ∉ convexHull ℝ {p, p + s • u, p + s • R60 u}) := by
  have hx' := hx
  rw [hull_eq_coords p u hu s hs] at hx'
  obtain ⟨hα0, hβ0, hαβs⟩ := hx'
  set α := (basisCoords u (x - p)).1
  set β := (basisCoords u (x - p)).2
  set a := (basisCoords u w).1
  set b := (basisCoords u w).2
  obtain ⟨ha0, hb0, hab0⟩ := unaligned_basisCoords_nonzero hu hw hal hun
  have hc1 : Continuous (fun z : Plane => (basisCoords u z).1) := continuous_fst.comp (continuous_basisCoords u)
  have hc2 : Continuous (fun z : Plane => (basisCoords u z).2) := continuous_snd.comp (continuous_basisCoords u)
  have hc12 : Continuous (fun z : Plane => (basisCoords u z).1 + (basisCoords u z).2) := hc1.add hc2
  by_cases hbad : (α = 0 ∧ a < 0) ∨ (β = 0 ∧ b < 0) ∨ (α + β = s ∧ 0 < a + b)
  · right
    rcases hbad with ⟨hα, ha⟩ | ⟨hβ, hb⟩ | ⟨hαβ, hab⟩
    · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc1.continuousAt (-a / 2) (by linarith)
      refine ⟨δ, hδ, fun w' hw' t ht hmem => ?_⟩
      rw [hull_eq_coords p u hu s hs] at hmem
      have hsub : x + t • w' - p = (x - p) + t • w' := by abel
      have h1 := hmem.1; rw [hsub, basisCoords_add, basisCoords_smul] at h1
      have hdist : dist ((basisCoords u w').1) a < -a / 2 := hball (by rwa [dist_eq_norm])
      rw [Real.dist_eq, abs_lt] at hdist
      have ha' : (basisCoords u w').1 < 0 := by linarith
      nlinarith
    · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc2.continuousAt (-b / 2) (by linarith)
      refine ⟨δ, hδ, fun w' hw' t ht hmem => ?_⟩
      rw [hull_eq_coords p u hu s hs] at hmem
      have hsub : x + t • w' - p = (x - p) + t • w' := by abel
      have h2 := hmem.2.1; rw [hsub, basisCoords_add, basisCoords_smul] at h2
      have hdist : dist ((basisCoords u w').2) b < -b / 2 := hball (by rwa [dist_eq_norm])
      rw [Real.dist_eq, abs_lt] at hdist
      have hb' : (basisCoords u w').2 < 0 := by linarith
      nlinarith
    · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc12.continuousAt ((a + b) / 2) (by linarith)
      refine ⟨δ, hδ, fun w' hw' t ht hmem => ?_⟩
      rw [hull_eq_coords p u hu s hs] at hmem
      have hsub : x + t • w' - p = (x - p) + t • w' := by abel
      have h3 := hmem.2.2; rw [hsub, basisCoords_add, basisCoords_smul] at h3
      have hdist : dist ((basisCoords u w').1 + (basisCoords u w').2) (a + b) < (a + b) / 2 :=
        hball (by rwa [dist_eq_norm])
      rw [Real.dist_eq, abs_lt] at hdist
      have hab' : 0 < (basisCoords u w').1 + (basisCoords u w').2 := by linarith
      nlinarith
  · left
    push_neg at hbad
    obtain ⟨hbad1, hbad2, hbad3⟩ := hbad
    have hα_good : 0 < α ∨ 0 < a := by
      rcases eq_or_lt_of_le hα0 with h | h
      · right; exact lt_of_le_of_ne (hbad1 h.symm) ha0.symm
      · left; exact h
    have hβ_good : 0 < β ∨ 0 < b := by
      rcases eq_or_lt_of_le hβ0 with h | h
      · right; exact lt_of_le_of_ne (hbad2 h.symm) hb0.symm
      · left; exact h
    have hαβ_good : α + β < s ∨ a + b < 0 := by
      rcases eq_or_lt_of_le hαβs with h | h
      · right; exact lt_of_le_of_ne (hbad3 h) hab0
      · left; exact h
    -- Bound |a'|, |b'|, |a'+b'| and keep signs near w
    obtain ⟨δ1, hδ1, hb1⟩ := Metric.continuousAt_iff.mp hc1.continuousAt (|a| / 2) (by positivity)
    obtain ⟨δ2, hδ2, hb2⟩ := Metric.continuousAt_iff.mp hc2.continuousAt (|b| / 2) (by positivity)
    obtain ⟨δ3, hδ3, hb3⟩ := Metric.continuousAt_iff.mp hc12.continuousAt (|a + b| / 2) (by positivity)
    set M := max (|a| * 2) (max (|b| * 2) (|a + b| * 2)) + 1
    have hM : 0 < M := by positivity
    let δα : ℝ := if 0 < α then α / M else 1
    let δβ : ℝ := if 0 < β then β / M else 1
    let δs : ℝ := if α + β < s then (s - (α + β)) / M else 1
    have hδα : 0 < δα := by dsimp [δα]; split_ifs with h <;> positivity
    have hδβ : 0 < δβ := by dsimp [δβ]; split_ifs with h <;> positivity
    have hδs : 0 < δs := by
      dsimp [δs]; split_ifs with h
      · exact div_pos (by linarith) hM
      · norm_num
    set δ := min (min δ1 (min δ2 δ3)) (min δα (min δβ δs))
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, fun w' hw' t ht => ?_⟩
    rw [mem_interior_hull_iff p u hu s hs]
    have hsub : x + t • w' - p = (x - p) + t • w' := by abel
    rw [hsub, basisCoords_add, basisCoords_smul]
    have hd1 : dist ((basisCoords u w').1) a < |a| / 2 :=
      hb1 (by rw [dist_eq_norm]; exact lt_of_lt_of_le hw' (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hd2 : dist ((basisCoords u w').2) b < |b| / 2 :=
      hb2 (by rw [dist_eq_norm]; exact lt_of_lt_of_le hw' (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    have hd3 : dist ((basisCoords u w').1 + (basisCoords u w').2) (a + b) < |a + b| / 2 :=
      hb3 (by rw [dist_eq_norm]; exact lt_of_lt_of_le hw' (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    rw [Real.dist_eq, abs_lt] at hd1 hd2 hd3
    have ht0 : 0 < t := ht.1
    have hta : t < δα := lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    have htb : t < δβ := lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hts : t < δs := lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have ha_bound : |(basisCoords u w').1| ≤ M := by
      have h1 : |a| * 2 ≤ M := by dsimp [M]; linarith [le_max_left (|a| * 2) (max (|b| * 2) (|a + b| * 2))]
      rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self a]
    have hb_bound : |(basisCoords u w').2| ≤ M := by
      have h1 : |b| * 2 ≤ M := by
        dsimp [M]
        linarith [le_trans (le_max_left (|b| * 2) (|a + b| * 2)) (le_max_right (|a| * 2) _)]
      rw [abs_le]; constructor <;> linarith [neg_abs_le b, le_abs_self b]
    have hab_bound : |(basisCoords u w').1 + (basisCoords u w').2| ≤ M := by
      have h1 : |a + b| * 2 ≤ M := by
        dsimp [M]
        linarith [le_trans (le_max_right (|b| * 2) (|a + b| * 2)) (le_max_right (|a| * 2) _)]
      rw [abs_le]; constructor <;> linarith [neg_abs_le (a + b), le_abs_self (a + b)]
    refine ⟨?_, ?_, ?_⟩
    · rcases hα_good with hαp | hap
      · simp only [δα, if_pos hαp] at hta
        have htm : t * M < α := (lt_div_iff₀ hM).mp hta
        have := (abs_le.mp ha_bound).1
        nlinarith
      · have : 0 < (basisCoords u w').1 := by rw [abs_of_pos hap] at hd1; linarith
        nlinarith
    · rcases hβ_good with hβp | hbp
      · simp only [δβ, if_pos hβp] at htb
        have htm : t * M < β := (lt_div_iff₀ hM).mp htb
        have := (abs_le.mp hb_bound).1
        nlinarith
      · have : 0 < (basisCoords u w').2 := by rw [abs_of_pos hbp] at hd2; linarith
        nlinarith
    · rcases hαβ_good with hsp | habn
      · simp only [δs, if_pos hsp] at hts
        have htm : t * M < s - (α + β) := (lt_div_iff₀ hM).mp hts
        have := (abs_le.mp hab_bound).2
        nlinarith
      · have : (basisCoords u w').1 + (basisCoords u w').2 < 0 := by
          rw [abs_of_neg habn] at hd3; linarith
        nlinarith

/-- Pick a vector v not orthogonal to any vector in a finite family of nonzero vectors. -/
lemma pick_generic_vector {m : ℕ} (e : Fin m → Plane) (he : ∀ k, e k ≠ 0) :
    ∃ v : Plane, ∀ k : Fin m, @inner ℝ Plane _ v (e k) ≠ 0 := by
  let vq (q : ℕ) : Plane := WithLp.toLp 2 ![1, (q : ℝ)]
  -- For each k, at most one q satisfies inner (vq q) (e k) = 0
  have huniq : ∀ k : Fin m, ∀ q₁ q₂ : ℕ,
      @inner ℝ Plane _ (vq q₁) (e k) = 0 → @inner ℝ Plane _ (vq q₂) (e k) = 0 → q₁ = q₂ := by
    intro k q₁ q₂ h1 h2
    rw [inner_plane] at h1 h2
    simp only [vq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_mul] at h1 h2
    by_contra hne
    have hne' : (q₁ : ℝ) ≠ (q₂ : ℝ) := by exact_mod_cast hne
    have he1 : e k 1 = 0 := by
      have : ((q₁ : ℝ) - (q₂ : ℝ)) * e k 1 = 0 := by linear_combination h1 - h2
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne')
    have he0 : e k 0 = 0 := by rw [he1, mul_zero, add_zero] at h1; exact h1
    apply he k
    ext i; fin_cases i <;> assumption
  let bad : Finset ℕ := (Finset.range (m + 1)).filter (fun q => ∃ k : Fin m, @inner ℝ Plane _ (vq q) (e k) = 0)
  have hcard : bad.card ≤ m := by
    have hsub : bad ⊆ Finset.univ.biUnion (fun k : Fin m =>
        (Finset.range (m + 1)).filter (fun q => @inner ℝ Plane _ (vq q) (e k) = 0)) := by
      intro q hq
      simp only [bad, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq ⊢
      obtain ⟨hqr, k, hk⟩ := hq
      exact ⟨k, hqr, hk⟩
    calc bad.card
        ≤ (Finset.univ.biUnion (fun k : Fin m =>
            (Finset.range (m + 1)).filter (fun q => @inner ℝ Plane _ (vq q) (e k) = 0))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ k : Fin m, ((Finset.range (m + 1)).filter (fun q => @inner ℝ Plane _ (vq q) (e k) = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin m, 1 := by
          apply Finset.sum_le_sum
          intro k _
          exact Finset.card_le_one.mpr (fun q₁ h1 q₂ h2 =>
            huniq k q₁ q₂ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
      _ = m := by simp
  have hlt : bad.card < (Finset.range (m + 1)).card := by rw [Finset.card_range]; omega
  obtain ⟨q, hq_mem, hq_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨vq q, fun k hk => hq_not ?_⟩
  exact Finset.mem_filter.mpr ⟨hq_mem, k, hk⟩

/-- If x maximizes inner v · on a triangle T and v is not orthogonal to any edge of T,
    then x must be a vertex of T, so T has a frame anchored at x. -/
lemma maximizer_is_vertex {p u v x : Plane} {s : ℝ} (hu : ‖u‖ = 1) (hs : 0 < s)
    (hx : x ∈ convexHull ℝ {p, p + s • u, p + s • R60 u})
    (hmax : ∀ y ∈ convexHull ℝ {p, p + s • u, p + s • R60 u}, @inner ℝ Plane _ v y ≤ @inner ℝ Plane _ v x)
    (hv1 : @inner ℝ Plane _ v u ≠ 0)
    (hv2 : @inner ℝ Plane _ v (R60 u) ≠ 0)
    (hv3 : @inner ℝ Plane _ v (R60 (R60 u)) ≠ 0) :
    ∃ w : Plane, ‖w‖ = 1 ∧ (w = u ∨ w = R60 (R60 u) ∨ w = R60 (R60 (R60 (R60 u)))) ∧
      convexHull ℝ {p, p + s • u, p + s • R60 u} = convexHull ℝ {x, x + s • w, x + s • R60 w} := by
  have hx' := hx
  rw [hull_eq_coords p u hu s hs] at hx'
  obtain ⟨hα0, hβ0, hαβs⟩ := hx'
  set α := (basisCoords u (x - p)).1
  set β := (basisCoords u (x - p)).2
  have hx_eq : x = p + α • u + β • R60 u := by
    have := basisCoords_eq u (x - p) hu
    calc x = p + (x - p) := by abel
    _ = p + (α • u + β • R60 u) := by rw [← this]
    _ = p + α • u + β • R60 u := by abel
  have hvp : @inner ℝ Plane _ v p ≤ @inner ℝ Plane _ v x := hmax p (subset_convexHull ℝ _ (by simp))
  have hvq : @inner ℝ Plane _ v (p + s • u) ≤ @inner ℝ Plane _ v x := hmax _ (subset_convexHull ℝ _ (by simp))
  have hvr : @inner ℝ Plane _ v (p + s • R60 u) ≤ @inner ℝ Plane _ v x := hmax _ (subset_convexHull ℝ _ (by simp))
  have hlin : @inner ℝ Plane _ v x = @inner ℝ Plane _ v p + α * @inner ℝ Plane _ v u + β * @inner ℝ Plane _ v (R60 u) := by
    rw [hx_eq, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
  have hlinq : @inner ℝ Plane _ v (p + s • u) = @inner ℝ Plane _ v p + s * @inner ℝ Plane _ v u := by
    rw [inner_add_right, inner_smul_right]
  have hlinr : @inner ℝ Plane _ v (p + s • R60 u) = @inner ℝ Plane _ v p + s * @inner ℝ Plane _ v (R60 u) := by
    rw [inner_add_right, inner_smul_right]
  have h3' : @inner ℝ Plane _ v (R60 u) ≠ @inner ℝ Plane _ v u := by
    intro heq; apply hv3; rw [R60_sq, inner_sub_right, heq, sub_self]
  -- Now compare the 3 vertex values: inner v p, inner v p + s * inner v u, inner v p + s * inner v (R60 u)
  -- They are pairwise distinct!
  by_cases h1 : @inner ℝ Plane _ v u < 0 ∧ @inner ℝ Plane _ v (R60 u) < 0
  · have hα : α = 0 := by nlinarith
    have hβ : β = 0 := by nlinarith
    have hxp : x = p := by rw [hx_eq, hα, hβ]; simp
    exact ⟨u, hu, Or.inl rfl, by rw [hxp]⟩
  · by_cases h2 : 0 < @inner ℝ Plane _ v u ∧ @inner ℝ Plane _ v (R60 u) < @inner ℝ Plane _ v u
    · have hβ : β = 0 := by nlinarith
      have hα : α = s := by nlinarith
      have hxq : x = p + s • u := by rw [hx_eq, hα, hβ]; simp
      refine ⟨R60 (R60 u), by rw [R60_norm, R60_norm, hu], Or.inr (Or.inl rfl), ?_⟩
      rw [hxq]; exact triangle_shift_vertex p u s
    · have h3 : 0 < @inner ℝ Plane _ v (R60 u) ∧ @inner ℝ Plane _ v u < @inner ℝ Plane _ v (R60 u) := by
        rcases lt_or_gt_of_ne hv1 with ha | ha <;> rcases lt_or_gt_of_ne hv2 with hb | hb <;>
          rcases lt_or_gt_of_ne h3' with hc | hc <;> first | exact ⟨hb, hc⟩ | (exfalso; exact h1 ⟨ha, hb⟩) | (exfalso; exact h2 ⟨ha, hc⟩) | linarith
      have hα : α = 0 := by nlinarith
      have hβ : β = s := by nlinarith
      have hxr : x = p + s • R60 u := by rw [hx_eq, hα, hβ]; simp
      have hsh1 := triangle_shift_vertex p u s
      have hsh2 := triangle_shift_vertex (p + s • u) (R60 (R60 u)) s
      have hxr' : (p + s • u) + s • R60 (R60 u) = x := by rw [hxr, R60_sq, smul_sub]; abel
      refine ⟨R60 (R60 (R60 (R60 u))), by simp [R60_norm, hu], Or.inr (Or.inr rfl), ?_⟩
      rw [hsh1, hsh2, hxr']

/-- Complete geometric alignment theorem (R2.H1): every tile in a dissection of an equilateral
    triangle S into equilateral triangles is a translate of a signed scalar multiple of S. -/
theorem geometric_alignment :
    ∀ (n : ℕ) (L : ℝ) (S : Set Plane) (s : Fin n → ℕ) (T : Fin n → Set Plane),
      IsEquilateralTriangle L S → (∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) →
      (⋃ i, T i) = S → (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) →
      ∀ i, ∃ (d : ℤ) (v : Plane), d.natAbs = s i ∧ T i = (fun x => ((d : ℝ) / L) • x + v) '' S := by
  intro n L S s T hS hT hcover hdisj
  obtain ⟨pS, uS, huS, hS_eq⟩ := equilateral_oriented hS
  have hL : 0 < L := hS.1
  -- Extract oriented frames for all tiles
  choose p u hu hT_eq using fun i => equilateral_oriented (hT i)
  have hs_pos : ∀ i, (0 : ℝ) < (s i : ℝ) := fun i => (hT i).1
  -- Suffices to show every tile is aligned
  suffices hall : ∀ i : Fin n, IsAligned uS (u i) by
    intro i
    obtain ⟨d, v, hd, hEq⟩ := aligned_gives_signed_scale (pS := pS) (p := p i) hL (hall i)
    exact ⟨d, v, hd, by rw [hT_eq i, hS_eq, hEq]⟩
  by_contra hnot
  push_neg at hnot
  -- B is the nonempty finset of unaligned tiles
  classical
  let B : Finset (Fin n) := Finset.univ.filter (fun i => ¬ IsAligned uS (u i))
  have hB_ne : B.Nonempty := by
    obtain ⟨i0, hi0⟩ := hnot
    exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩⟩
  -- Pick generic direction v not orthogonal to any edge of any tile (3*n edges)
  let edgeVec (k : Fin (3 * n)) : Plane :=
    let i : Fin n := ⟨k.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    match k.val % 3 with
    | 0 => u i
    | 1 => R60 (u i)
    | _ => R60 (R60 (u i))
  have hedge_ne : ∀ k : Fin (3 * n), edgeVec k ≠ 0 := by
    intro k
    dsimp only [edgeVec]
    set i : Fin n := ⟨k.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    have hu1 : ‖u i‖ = 1 := hu i
    split <;> intro h0
    · rw [h0, norm_zero] at hu1; norm_num at hu1
    · have := R60_norm (u i); rw [h0, norm_zero, hu1] at this; norm_num at this
    · have := R60_norm (R60 (u i)); rw [h0, norm_zero, R60_norm, hu1] at this; norm_num at this
  obtain ⟨v, hv⟩ := pick_generic_vector edgeVec hedge_ne
  have hv_edges : ∀ i : Fin n,
      @inner ℝ Plane _ v (u i) ≠ 0 ∧
      @inner ℝ Plane _ v (R60 (u i)) ≠ 0 ∧
      @inner ℝ Plane _ v (R60 (R60 (u i))) ≠ 0 := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hv ⟨3 * i.val, by omega⟩
      dsimp only [edgeVec] at h0
      have hdiv : (3 * i.val) / 3 = i.val := by omega
      have hmod : (3 * i.val) % 3 = 0 := by omega
      simpa [hdiv, hmod] using h0
    · have h1 := hv ⟨3 * i.val + 1, by omega⟩
      dsimp only [edgeVec] at h1
      have hdiv : (3 * i.val + 1) / 3 = i.val := by omega
      have hmod : (3 * i.val + 1) % 3 = 1 := by omega
      simpa [hdiv, hmod] using h1
    · have h2 := hv ⟨3 * i.val + 2, by omega⟩
      dsimp only [edgeVec] at h2
      have hdiv : (3 * i.val + 2) / 3 = i.val := by omega
      have hmod : (3 * i.val + 2) % 3 = 2 := by omega
      simpa [hdiv, hmod] using h2
  -- Maximize inner v · on K = ⋃ i ∈ B, T i
  let K : Set Plane := ⋃ i ∈ B, T i
  have hT_compact : ∀ i : Fin n, IsCompact (T i) := fun i => by
    rw [hT_eq i]
    exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.toFinite _)
  have hK_compact : IsCompact K := B.isCompact_biUnion (fun i _ => hT_compact i)
  have hK_ne : K.Nonempty := by
    obtain ⟨i0, hi0⟩ := hB_ne
    refine ⟨p i0, Set.mem_biUnion hi0 ?_⟩
    rw [hT_eq i0]; exact subset_convexHull ℝ _ (by simp)
  have hcont : ContinuousOn (fun x : Plane => @inner ℝ Plane _ v x) K :=
    (innerSL ℝ v).continuous.continuousOn
  obtain ⟨xStar, hxStar_mem, hxStar_max⟩ := hK_compact.exists_isMaxOn hK_ne hcont
  have hxStar_le : ∀ i ∈ B, ∀ y ∈ T i, @inner ℝ Plane _ v y ≤ @inner ℝ Plane _ v xStar :=
    fun i hi y hy => hxStar_max (Set.mem_biUnion hi hy)
  -- Key step: given i ∈ B with cone [w, R60 w] at xStar, find j ∈ B with cone [R60Inv w, w] at xStar!
  have hstep : ∀ (i : Fin n), i ∈ B → ∀ (w : Plane), ‖w‖ = 1 → ¬ IsAligned uS w →
      T i = convexHull ℝ {xStar, xStar + (s i : ℝ) • w, xStar + (s i : ℝ) • R60 w} →
      ∃ j ∈ B, T j = convexHull ℝ {xStar, xStar + (s j : ℝ) • R60Inv w, xStar + (s j : ℝ) • w} := by
    intro i hi w hw hun hTi
    -- 1. S contains a neighborhood of ray w at xStar
    have hxStar_S : xStar ∈ S := by
      rw [← hcover]; exact Set.mem_iUnion.mpr ⟨i, by rw [hTi]; exact subset_convexHull ℝ _ (by simp)⟩
    have hS_in : ∃ δS > 0, ∀ w' : Plane, ‖w' - w‖ < δS → ∀ t ∈ Set.Ioo (0 : ℝ) δS, xStar + t • w' ∈ S := by
      rw [hS_eq] at hxStar_S ⊢
      rcases aligned_ray_dichotomy huS hw hL ⟨0, rfl⟩ hun hxStar_S with ⟨δ, hδ, h⟩ | ⟨δ, hδ, h⟩
      · exact ⟨δ, hδ, fun w' hw' t ht => interior_subset (h w' hw' t ht)⟩
      · -- Contradiction: T i ⊆ S contains points xStar + t • (w + ε • R60 w)
        exfalso
        set ε := min (δ / 2) (1 / 2)
        have hε : 0 < ε := by positivity
        set w' := w + ε • R60 w
        have hw'_dist : ‖w' - w‖ < δ := by
          have : w' - w = ε • R60 w := by simp [w']
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hε, R60_norm, hw, mul_one]
          linarith [min_le_left (δ / 2) (1 / 2 : ℝ)]
        set t := (s i : ℝ) / (2 * (1 + ε))
        have ht : 0 < t := div_pos (hs_pos i) (by linarith)
        have hmem_Ti : xStar + t • w' ∈ T i := by
          rw [hTi, hull_eq_coords xStar w hw (s i : ℝ) (hs_pos i)]
          simp only [Set.mem_setOf_eq]
          have hsub : xStar + t • w' - xStar = t • w + (t * ε) • R60 w := by
            simp only [w', smul_add, smul_smul]; abel
          rw [hsub, basisCoords_unique w hw]
          refine ⟨ht.le, (mul_pos ht hε).le, ?_⟩
          have hsum : t + t * ε = (s i : ℝ) / 2 := by
            dsimp [t]; field_simp [show (1 + ε) ≠ 0 by linarith]
          linarith [hs_pos i]
        have hmem_S : xStar + t • w' ∈ convexHull ℝ {pS, pS + L • uS, pS + L • R60 uS} := by
          rw [← hS_eq, ← hcover]; exact Set.mem_iUnion.mpr ⟨i, hmem_Ti⟩
        exact h w' hw'_dist t ht hmem_S
    obtain ⟨δS, hδS, hS_cov⟩ := hS_in
    -- 2. For every tile k that is either aligned OR does not contain xStar, it avoids a cone around w
    have havoid : ∀ k : Fin n, (IsAligned uS (u k) ∨ xStar ∉ T k) →
        ∃ δ > 0, ∀ w' : Plane, ‖w' - w‖ < δ → ∀ t ∈ Set.Ioo (0 : ℝ) δ, xStar + t • w' ∉ T k := by
      intro k hk
      by_cases hx_k : xStar ∈ T k
      · have hal_k : IsAligned uS (u k) := hk.resolve_right (not_not.mpr hx_k)
        have hx_k' := hx_k; rw [hT_eq k] at hx_k'
        rcases aligned_ray_dichotomy (hu k) hw (hs_pos k) hal_k hun hx_k' with ⟨δ, hδ, h⟩ | ⟨δ, hδ, h⟩
        · -- Contradiction with disjoint interiors of T i and T k!
          exfalso
          set ε := min (δ / 2) (1 / 2)
          have hε : 0 < ε := by positivity
          set w' := w + ε • R60 w
          have hw'_dist : ‖w' - w‖ < δ := by
            have : w' - w = ε • R60 w := by simp [w']
            rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hε, R60_norm, hw, mul_one]
            linarith [min_le_left (δ / 2) (1 / 2 : ℝ)]
          set t := min (δ / 2) ((s i : ℝ) / (2 * (1 + ε)))
          have ht : 0 < t := lt_min (half_pos hδ) (div_pos (hs_pos i) (by linarith))
          have ht_lt : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
          have hmem_k : xStar + t • w' ∈ interior (T k) := by rw [hT_eq k]; exact h w' hw'_dist t ⟨ht, ht_lt⟩
          have hmem_i : xStar + t • w' ∈ interior (T i) := by
            rw [hTi, mem_interior_hull_iff xStar w hw (s i : ℝ) (hs_pos i)]
            have hsub : xStar + t • w' - xStar = t • w + (t * ε) • R60 w := by
              simp only [w', smul_add, smul_smul]; abel
            rw [hsub, basisCoords_unique w hw]
            have ht2 : t * (1 + ε) ≤ (s i : ℝ) / 2 := by
              have := min_le_right (δ / 2) ((s i : ℝ) / (2 * (1 + ε)))
              have h1e : 0 < 1 + ε := by linarith
              calc t * (1 + ε) ≤ ((s i : ℝ) / (2 * (1 + ε))) * (1 + ε) :=
                    mul_le_mul_of_nonneg_right this h1e.le
                _ = (s i : ℝ) / 2 := by field_simp [h1e.ne']
            exact ⟨ht, mul_pos ht hε, by linarith [hs_pos i]⟩
          have hne_ik : i ≠ k := fun heq => (Finset.mem_filter.mp hi).2 (heq ▸ hal_k)
          exact Set.disjoint_left.mp (hdisj i k hne_ik) hmem_i hmem_k
        · exact ⟨δ, hδ, fun w' hw' t ht => by rw [hT_eq k]; exact h w' hw' t ht.1⟩
      · -- xStar ∉ T k, and T k is closed (compact), so open ball around xStar avoids T k
        have hopen : IsOpen (T k)ᶜ := (hT_compact k).isClosed.isOpen_compl
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen xStar hx_k
        set δ := min (1 : ℝ) (r / 3)
        refine ⟨δ, by positivity, fun w' hw' t ht hmem => ?_⟩
        have hw'_norm : ‖w'‖ ≤ 2 := by
          have : ‖w'‖ ≤ ‖w' - w‖ + ‖w‖ := by simpa using norm_add_le (w' - w) w
          have hδ1 : δ ≤ 1 := min_le_left _ _
          linarith
        have hdist : dist (xStar + t • w') xStar < r := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
          have htδ : t < r / 3 := lt_of_lt_of_le ht.2 (min_le_right _ _)
          nlinarith [norm_nonneg w']
        exact hball hdist hmem
    -- Take minimum δ over S and all avoid-tiles
    let Avoid : Finset (Fin n) := Finset.univ.filter (fun k => IsAligned uS (u k) ∨ xStar ∉ T k)
    choose δk hδk_pos hδk_avoid using fun k : {k : Fin n // k ∈ Avoid} =>
      havoid k.1 (Finset.mem_filter.mp k.2).2
    let δAll : ℝ := Finset.univ.fold min δS (fun k : {k : Fin n // k ∈ Avoid} => δk k)
    have hδAll_pos : 0 < δAll := by
      -- Prove inductively via Finset.fold
      have hmem : ∀ (A : Finset {k : Fin n // k ∈ Avoid}),
          0 < A.fold min δS (fun k => δk k) := by
        intro A
        refine Finset.induction_on A (by simpa using hδS) ?_
        intro a A' _ ih
        rw [Finset.fold_insert_idem]
        exact lt_min (hδk_pos a) ih
      exact hmem Finset.univ
    have hδAll_le_S : δAll ≤ δS := by
      have hmem : ∀ (A : Finset {k : Fin n // k ∈ Avoid}), A.fold min δS (fun k => δk k) ≤ δS := by
        intro A; refine Finset.induction_on A le_rfl ?_
        intro a A' _ ih; rw [Finset.fold_insert_idem]; exact le_trans (min_le_right _ _) ih
      exact hmem Finset.univ
    have hδAll_le_k : ∀ k : {k : Fin n // k ∈ Avoid}, δAll ≤ δk k := by
      intro k
      have hmem : ∀ (A : Finset {k : Fin n // k ∈ Avoid}), k ∈ A → A.fold min δS (fun j => δk j) ≤ δk k := by
        intro A
        refine Finset.induction_on A (fun hkA => by simp at hkA) ?_
        intro a A' _ ih hkA
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hkA with rfl | hA'
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (ih hA')
      exact hmem Finset.univ (Finset.mem_univ k)
    -- Sequence of clockwise probes q_m = xStar + t_m • (w - ε_m • R60 w)
    let εm (m : ℕ) : ℝ := δAll / (2 * (m + 1 : ℝ))
    let tm (m : ℕ) : ℝ := δAll / 2
    let wm (m : ℕ) : Plane := w - εm m • R60 w
    let qm (m : ℕ) : Plane := xStar + tm m • wm m
    -- For every m, qm m ∈ S and avoids every k ∈ Avoid, so qm m ∈ T j for some j ∈ B with xStar ∈ T j!
    have hqm_cov : ∀ m : ℕ, ∃ j : Fin n, j ∈ B ∧ xStar ∈ T j ∧ qm m ∈ T j := by
      intro m
      have hεm_pos : 0 < εm m := div_pos hδAll_pos (by positivity)
      have hwm_dist : ‖wm m - w‖ < δAll := by
        have : wm m - w = -(εm m • R60 w) := by simp [wm]
        rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hεm_pos, R60_norm, hw, mul_one]
        have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
        have : δAll / (2 * (m + 1 : ℝ)) ≤ δAll / 2 :=
          div_le_div_of_nonneg_left hδAll_pos.le (by norm_num) (by linarith)
        linarith
      have htm_mem : tm m ∈ Set.Ioo (0 : ℝ) δAll := ⟨half_pos hδAll_pos, half_lt_self hδAll_pos⟩
      have hqm_S : qm m ∈ S := hS_cov (wm m) (lt_of_lt_of_le hwm_dist hδAll_le_S) (tm m)
        ⟨htm_mem.1, lt_of_lt_of_le htm_mem.2 hδAll_le_S⟩
      rw [← hcover] at hqm_S
      obtain ⟨j, hj_mem⟩ := Set.mem_iUnion.mp hqm_S
      by_cases hj_av : j ∈ Avoid
      · exfalso
        exact hδk_avoid ⟨j, hj_av⟩ (wm m) (lt_of_lt_of_le hwm_dist (hδAll_le_k ⟨j, hj_av⟩)) (tm m)
          ⟨htm_mem.1, lt_of_lt_of_le htm_mem.2 (hδAll_le_k ⟨j, hj_av⟩)⟩ hj_mem
      · simp only [Avoid, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hj_av
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_av.1⟩, hj_av.2, hj_mem⟩
    -- Pigeonhole: some single j ∈ B with xStar ∈ T j contains qm m for infinitely many m!
    choose jm hjm_B hjm_x hjm_q using hqm_cov
    have hinf : ∃ j : Fin n, Set.Infinite {m : ℕ | jm m = j} := by
      obtain ⟨j, hj⟩ := Finite.exists_infinite_fiber jm
      exact ⟨j, Set.infinite_coe_iff.mp hj⟩
    obtain ⟨j, hj_inf⟩ := hinf
    obtain ⟨m0, hm0⟩ := hj_inf.nonempty
    have hj_B : j ∈ B := hm0 ▸ hjm_B m0
    have hj_x : xStar ∈ T j := hm0 ▸ hjm_x m0
    -- By maximizer_is_vertex, T j has a frame anchored at xStar with unit vector wj!
    have hj_x' : xStar ∈ convexHull ℝ {p j, p j + (s j : ℝ) • u j, p j + (s j : ℝ) • R60 (u j)} := by
      rwa [← hT_eq j]
    have hj_max : ∀ y ∈ convexHull ℝ {p j, p j + (s j : ℝ) • u j, p j + (s j : ℝ) • R60 (u j)},
        @inner ℝ Plane _ v y ≤ @inner ℝ Plane _ v xStar := by
      intro y hy; exact hxStar_le j hj_B y (by rwa [hT_eq j])
    obtain ⟨wj, hwj, _, hTj_eq⟩ := maximizer_is_vertex (hu j) (hs_pos j) hj_x' hj_max
      (hv_edges j).1 (hv_edges j).2.1 (hv_edges j).2.2
    have hTj : T j = convexHull ℝ {xStar, xStar + (s j : ℝ) • wj, xStar + (s j : ℝ) • R60 wj} := by
      rw [hT_eq j, hTj_eq]
    -- Show i ≠ j because qm m0 ∉ T i (its R60 w coord is -tm * εm < 0!)
    have hij : i ≠ j := by
      intro heq
      have hqm0 : qm m0 ∈ T i := heq ▸ (hm0 ▸ hjm_q m0)
      rw [hTi, hull_eq_coords xStar w hw (s i : ℝ) (hs_pos i)] at hqm0
      have hsub : qm m0 - xStar = (tm m0) • w + (-(tm m0 * εm m0)) • R60 w := by
        simp only [qm, wm, smul_sub, smul_smul, add_sub_cancel_left, neg_smul]; abel
      have h2 := hqm0.2.1
      rw [hsub, basisCoords_unique w hw] at h2
      dsimp at h2
      have hpos : 0 < tm m0 * εm m0 := mul_pos (half_pos hδAll_pos) (div_pos hδAll_pos (by positivity))
      linarith
    -- Take coordinates of w in basis {wj, R60 wj}: (a, b) = basisCoords wj w
    set a := (basisCoords wj w).1
    set b := (basisCoords wj w).2
    -- Since qm m ∈ T j for arbitrarily large m, tm m * (basisCoords wj (wm m)).{1,2} ≥ 0
    have hab_nonneg : 0 ≤ a ∧ 0 ≤ b := by
      have hlim : ∀ ε > 0, -ε ≤ a ∧ -ε ≤ b := by
        intro ε hε
        have hc := continuous_basisCoords wj
        obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hc.continuousAt ε hε
        -- Find m ∈ {m | jm m = j} large enough that εm m < η
        obtain ⟨N, hN⟩ := exists_nat_gt (δAll / (2 * η))
        obtain ⟨m, hm_eq, hm_gt⟩ := hj_inf.exists_gt N
        have hqm_mem : qm m ∈ T j := hm_eq ▸ hjm_q m
        rw [hTj, hull_eq_coords xStar wj hwj (s j : ℝ) (hs_pos j)] at hqm_mem
        simp only [Set.mem_setOf_eq] at hqm_mem
        have hsub : qm m - xStar = tm m • wm m := by simp [qm]
        rw [hsub, basisCoords_smul] at hqm_mem
        have htm_pos : 0 < tm m := half_pos hδAll_pos
        have ha' : 0 ≤ (basisCoords wj (wm m)).1 := nonneg_of_mul_nonneg_right hqm_mem.1 htm_pos
        have hb' : 0 ≤ (basisCoords wj (wm m)).2 := nonneg_of_mul_nonneg_right hqm_mem.2.1 htm_pos
        have hdist_w : dist (wm m) w < η := by
          rw [dist_eq_norm]
          have : wm m - w = -(εm m • R60 w) := by simp [wm]
          rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδAll_pos (by positivity)),
            R60_norm, hw, mul_one]
          have hNm : (N : ℝ) < (m + 1 : ℝ) := by exact_mod_cast (by omega : N < m + 1)
          have : δAll / (2 * η) < (m + 1 : ℝ) := lt_trans hN hNm
          have h1 : δAll < (m + 1 : ℝ) * (2 * η) := (div_lt_iff₀ (by positivity)).mp this
          exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
        have hdist_bc := hball hdist_w
        rw [Prod.dist_eq, max_lt_iff] at hdist_bc
        have h1 : |(basisCoords wj (wm m)).1 - a| < ε := by simpa [Real.dist_eq] using hdist_bc.1
        have h2 : |(basisCoords wj (wm m)).2 - b| < ε := by simpa [Real.dist_eq] using hdist_bc.2
        rw [abs_lt] at h1 h2
        exact ⟨by linarith, by linarith⟩
      constructor
      · by_contra hlt; push_neg at hlt; linarith [(hlim (-a / 2) (by linarith)).1]
      · by_contra hlt; push_neg at hlt; linarith [(hlim (-b / 2) (by linarith)).2]
    -- Cannot have BOTH a > 0 and b > 0, else T j interior meets T i interior near w!
    have hnot_both : ¬ (0 < a ∧ 0 < b) := by
      rintro ⟨hap, hbp⟩
      have hc := continuous_basisCoords wj
      obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hc.continuousAt (min (a / 2) (b / 2)) (by positivity)
      set ε := min (η / 2) (1 / 2)
      have hε : 0 < ε := by positivity
      set w' := w + ε • R60 w
      have hdist_w : dist w' w < η := by
        rw [dist_eq_norm]; have : w' - w = ε • R60 w := by simp [w']
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hε, R60_norm, hw, mul_one]
        linarith [min_le_left (η / 2) (1 / 2 : ℝ)]
      have hbc := hball hdist_w
      rw [Prod.dist_eq, max_lt_iff] at hbc
      have ha' : a / 2 < (basisCoords wj w').1 := by
        have h1 : |(basisCoords wj w').1 - a| < min (a / 2) (b / 2) := by simpa [Real.dist_eq] using hbc.1
        rw [abs_lt] at h1; linarith [min_le_left (a / 2) (b / 2)]
      have hb' : b / 2 < (basisCoords wj w').2 := by
        have h2 : |(basisCoords wj w').2 - b| < min (a / 2) (b / 2) := by simpa [Real.dist_eq] using hbc.2
        rw [abs_lt] at h2; linarith [min_le_right (a / 2) (b / 2)]
      set sum' := (basisCoords wj w').1 + (basisCoords wj w').2
      have hsum' : 0 < sum' := by linarith
      set t := min ((s i : ℝ) / (2 * (1 + ε))) ((s j : ℝ) / (2 * sum'))
      have ht : 0 < t := lt_min (div_pos (hs_pos i) (by linarith)) (div_pos (hs_pos j) (by positivity))
      have hi_int : xStar + t • w' ∈ interior (T i) := by
        rw [hTi, mem_interior_hull_iff xStar w hw (s i : ℝ) (hs_pos i)]
        have hsub : xStar + t • w' - xStar = t • w + (t * ε) • R60 w := by simp [w', smul_add, smul_smul]
        rw [hsub, basisCoords_unique w hw]
        have : t * (1 + ε) ≤ (s i : ℝ) / 2 := by
          have := min_le_left ((s i : ℝ) / (2 * (1 + ε))) ((s j : ℝ) / (2 * sum'))
          calc t * (1 + ε) ≤ ((s i : ℝ) / (2 * (1 + ε))) * (1 + ε) :=
                mul_le_mul_of_nonneg_right this (by linarith)
            _ = (s i : ℝ) / 2 := by field_simp [show (1 + ε) ≠ 0 by linarith]
        exact ⟨ht, mul_pos ht hε, by linarith [hs_pos i]⟩
      have hj_int : xStar + t • w' ∈ interior (T j) := by
        rw [hTj, mem_interior_hull_iff xStar wj hwj (s j : ℝ) (hs_pos j)]
        have hsub : xStar + t • w' - xStar = t • w' := by abel
        rw [hsub, basisCoords_smul]
        have : t * sum' ≤ (s j : ℝ) / 2 := by
          have := min_le_right ((s i : ℝ) / (2 * (1 + ε))) ((s j : ℝ) / (2 * sum'))
          calc t * sum' ≤ ((s j : ℝ) / (2 * sum')) * sum' :=
                mul_le_mul_of_nonneg_right this hsum'.le
            _ = (s j : ℝ) / 2 := by field_simp [hsum'.ne']
        exact ⟨mul_pos ht (by linarith), mul_pos ht (by linarith), by linarith [hs_pos j]⟩
      exact Set.disjoint_left.mp (hdisj i j hij) hi_int hj_int
    -- Therefore either a = 0 or b = 0!
    have hrep : w = a • wj + b • R60 wj := basisCoords_eq wj w hwj
    rcases eq_or_lt_of_le hab_nonneg.1 with ha0 | hap
    · -- a = 0 => w = b • R60 wj, b = 1 => R60 wj = w => wj = R60Inv w!
      have hw' : w = b • R60 wj := by rw [hrep, ← ha0, zero_smul, zero_add]
      have hb1 : b = 1 := by
        have := congrArg norm hw'
        rw [hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg hab_nonneg.2, R60_norm, hwj, mul_one] at this
        exact this.symm
      have hw_eq : R60 wj = w := by rw [hw', hb1, one_smul]
      have hwj_eq : wj = R60Inv w := by rw [← hw_eq, R60Inv_comp]
      exact ⟨j, hj_B, by rwa [hwj_eq, R60_comp_inv] at hTj⟩
    · -- b = 0 => w = a • wj, a = 1 => wj = w! Contradicts disjoint interiors of T i and T j!
      have hb0 : b = 0 := by
        rcases eq_or_lt_of_le hab_nonneg.2 with h | h
        · exact h.symm
        · exact absurd ⟨hap, h⟩ hnot_both
      have hw' : w = a • wj := by rw [hrep, hb0, zero_smul, add_zero]
      have ha1 : a = 1 := by
        have := congrArg norm hw'
        rw [hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg hab_nonneg.1, hwj, mul_one] at this
        exact this.symm
      have hwj_eq : wj = w := by rw [hw', ha1, one_smul]
      exfalso
      set t := min (s i : ℝ) (s j : ℝ) / 4
      have ht : 0 < t := div_pos (lt_min (hs_pos i) (hs_pos j)) (by norm_num)
      let z := xStar + t • w + t • R60 w
      have hz_i : z ∈ interior (T i) := by
        rw [hTi, mem_interior_hull_iff xStar w hw (s i : ℝ) (hs_pos i)]
        have hsub : z - xStar = t • w + t • R60 w := by simp [z]; abel
        rw [hsub, basisCoords_unique w hw]
        exact ⟨ht, ht, by dsimp [t]; linarith [min_le_left (s i : ℝ) (s j : ℝ), hs_pos i]⟩
      have hz_j : z ∈ interior (T j) := by
        rw [hTj, hwj_eq, mem_interior_hull_iff xStar w hw (s j : ℝ) (hs_pos j)]
        have hsub : z - xStar = t • w + t • R60 w := by simp [z]; abel
        rw [hsub, basisCoords_unique w hw]
        exact ⟨ht, ht, by dsimp [t]; linarith [min_le_right (s i : ℝ) (s j : ℝ), hs_pos j]⟩
      exact Set.disjoint_left.mp (hdisj i j hij) hz_i hz_j
  -- Now start from any i0 ∈ B containing xStar, and step 3 times!
  obtain ⟨i0, hi0_B, hi0_x⟩ := Set.mem_iUnion₂.mp hxStar_mem
  have hi0_x' : xStar ∈ convexHull ℝ {p i0, p i0 + (s i0 : ℝ) • u i0, p i0 + (s i0 : ℝ) • R60 (u i0)} := by
    rwa [← hT_eq i0]
  have hi0_max : ∀ y ∈ convexHull ℝ {p i0, p i0 + (s i0 : ℝ) • u i0, p i0 + (s i0 : ℝ) • R60 (u i0)},
      @inner ℝ Plane _ v y ≤ @inner ℝ Plane _ v xStar :=
    fun y hy => hxStar_le i0 hi0_B y (by rwa [hT_eq i0])
  obtain ⟨w0, hw0, hw0_cases, hTi0_eq⟩ := maximizer_is_vertex (hu i0) (hs_pos i0) hi0_x' hi0_max
    (hv_edges i0).1 (hv_edges i0).2.1 (hv_edges i0).2.2
  have hTi0 : T i0 = convexHull ℝ {xStar, xStar + (s i0 : ℝ) • w0, xStar + (s i0 : ℝ) • R60 w0} := by
    rw [hT_eq i0, hTi0_eq]
  have hw0_un : ¬ IsAligned uS w0 := by
    have hun0 : ¬ IsAligned uS (u i0) := (Finset.mem_filter.mp hi0_B).2
    rcases hw0_cases with rfl | rfl | rfl
    · exact hun0
    · exact fun h => hun0 (isAligned_R60_iff.mp (isAligned_R60_iff.mp h))
    · exact fun h => hun0 (isAligned_R60_iff.mp (isAligned_R60_iff.mp (isAligned_R60_iff.mp (isAligned_R60_iff.mp h))))
  have hw0_ne : @inner ℝ Plane _ v w0 ≠ 0 := by
    rcases hw0_cases with rfl | rfl | rfl
    · exact (hv_edges i0).1
    · exact (hv_edges i0).2.2
    · -- R60^4 (u i0) = -R60 (u i0)
      have h4 : R60 (R60 (R60 (R60 (u i0)))) = -R60 (u i0) := by
        rw [R60_cube]
      rw [h4, inner_neg_right, neg_ne_zero]
      exact (hv_edges i0).2.1
  -- Step 1, 2, 3 around xStar!
  obtain ⟨i1, hi1_B, hTi1⟩ := hstep i0 hi0_B w0 hw0 hw0_un hTi0
  have hw1 : ‖R60Inv w0‖ = 1 := by rw [R60Inv_norm, hw0]
  have hw1_un : ¬ IsAligned uS (R60Inv w0) := fun h => hw0_un (isAligned_R60Inv_iff.mp h)
  have hTi1' : T i1 = convexHull ℝ {xStar, xStar + (s i1 : ℝ) • R60Inv w0, xStar + (s i1 : ℝ) • R60 (R60Inv w0)} := by
    rwa [R60_comp_inv]
  obtain ⟨i2, hi2_B, hTi2⟩ := hstep i1 hi1_B (R60Inv w0) hw1 hw1_un hTi1'
  have hw2 : ‖R60Inv (R60Inv w0)‖ = 1 := by rw [R60Inv_norm, hw1]
  have hw2_un : ¬ IsAligned uS (R60Inv (R60Inv w0)) := fun h => hw1_un (isAligned_R60Inv_iff.mp h)
  have hTi2' : T i2 = convexHull ℝ {xStar, xStar + (s i2 : ℝ) • R60Inv (R60Inv w0), xStar + (s i2 : ℝ) • R60 (R60Inv (R60Inv w0))} := by
    rwa [R60_comp_inv]
  obtain ⟨i3, hi3_B, hTi3⟩ := hstep i2 hi2_B (R60Inv (R60Inv w0)) hw2 hw2_un hTi2'
  -- Now xStar + s_i0 • w0 ∈ T i0 and xStar + s_i3 • (-w0) ∈ T i3!
  have hmem0 : xStar + (s i0 : ℝ) • w0 ∈ T i0 := by rw [hTi0]; exact subset_convexHull ℝ _ (by simp)
  have hmem3 : xStar + (s i3 : ℝ) • (-w0) ∈ T i3 := by
    rw [hTi3, R60Inv_cube]; exact subset_convexHull ℝ _ (by simp)
  have hle0 : @inner ℝ Plane _ v (xStar + (s i0 : ℝ) • w0) ≤ @inner ℝ Plane _ v xStar :=
    hxStar_le i0 hi0_B _ hmem0
  have hle3 : @inner ℝ Plane _ v (xStar + (s i3 : ℝ) • (-w0)) ≤ @inner ℝ Plane _ v xStar :=
    hxStar_le i3 hi3_B _ hmem3
  rw [inner_add_right, inner_smul_right] at hle0 hle3
  rw [inner_neg_right] at hle3
  have h0 : @inner ℝ Plane _ v w0 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) (hs_pos i0)
  have h3 : 0 ≤ @inner ℝ Plane _ v w0 := by
    have : (s i3 : ℝ) * (-@inner ℝ Plane _ v w0) ≤ 0 := by linarith
    have : -@inner ℝ Plane _ v w0 ≤ 0 := nonpos_of_mul_nonpos_right this (hs_pos i3)
    linarith
  exact hw0_ne (le_antisymm h0 h3)

end OMA.P_oeis_a290653_Part2

namespace OMA.P_oeis_a290653_Part3A
def obOuter (L : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ L}

def obTile {n : ℕ} (a b : Fin n → ℝ) (d : Fin n → ℤ) (i : Fin n) : Set (ℝ × ℝ) :=
  if 0 < d i then
    {p : ℝ × ℝ | a i ≤ p.1 ∧ b i ≤ p.2 ∧ p.1 + p.2 ≤ a i + b i + (d i : ℝ)}
  else
    {p : ℝ × ℝ | p.1 ≤ a i ∧ p.2 ≤ b i ∧ a i + b i + (d i : ℝ) ≤ p.1 + p.2}

structure ObliqueDissection (n : ℕ) where
  L : ℝ
  hL : 0 < L
  a : Fin n → ℝ
  b : Fin n → ℝ
  d : Fin n → ℤ
  hd_nz : ∀ i, d i ≠ 0
  hd_inj : Function.Injective d
  hcover : (⋃ i, obTile a b d i) = obOuter L
  hdisj : ∀ i j, i ≠ j → Disjoint (interior (obTile a b d i)) (interior (obTile a b d j))
end OMA.P_oeis_a290653_Part3A

namespace OMA.P_oeis_a290653_Bridge

open OMA.S_oeis_a290653
open OMA.P_oeis_a290653_Part2
open OMA.P_oeis_a290653_Part3A

lemma hasPerfectDissection_to_oblique {n : ℕ} (h : HasPerfectDissection n) :
    Nonempty (ObliqueDissection n) := by
  obtain ⟨L, S, s, T, hS, hT, hcover, hdisj, hperf⟩ := h
  obtain ⟨pS, uS, huS, hS_eq⟩ := equilateral_oriented hS
  have hL : 0 < L := hS.1
  have halign := geometric_alignment n L S s T hS hT hcover hdisj
  choose d v hd_abs hT_img using halign
  have hd_nz : ∀ i, d i ≠ 0 := by
    intro i hd0
    have hs_pos : (0 : ℝ) < (s i : ℝ) := (hT i).1
    have hs0 : s i = 0 := by rw [← hd_abs i, hd0]; rfl
    rw [hs0] at hs_pos; simp at hs_pos
  have hd_inj : Function.Injective d := by
    intro i j hij
    by_contra hne
    have heq : T j = (fun x => x + (v j - v i)) '' T i := by
      rw [hT_img j, hT_img i, hij, Set.image_image]
      refine Set.image_congr fun x _ => ?_
      abel
    exact hperf i j hne (v j - v i) heq
  let Φ : (ℝ × ℝ) ≃ₜ Plane :=
    { toFun := fun p => pS + p.1 • uS + p.2 • R60 uS
      invFun := fun z => basisCoords uS (z - pS)
      left_inv := fun p => by
        have hsub : pS + p.1 • uS + p.2 • R60 uS - pS = p.1 • uS + p.2 • R60 uS := by abel
        dsimp only; rw [hsub, basisCoords_unique uS huS p.1 p.2]
      right_inv := fun z => by
        have hrep := basisCoords_eq uS (z - pS) huS
        calc pS + (basisCoords uS (z - pS)).1 • uS + (basisCoords uS (z - pS)).2 • R60 uS
            = pS + ((basisCoords uS (z - pS)).1 • uS + (basisCoords uS (z - pS)).2 • R60 uS) := by abel
          _ = pS + (z - pS) := by rw [← hrep]
          _ = z := by abel
      continuous_toFun := by fun_prop
      continuous_invFun := (continuous_basisCoords uS).comp (continuous_id.sub continuous_const) }
  have hS_pre : Φ ⁻¹' S = obOuter L := by
    ext p
    simp only [Set.mem_preimage, hS_eq, hull_eq_coords pS uS huS L hL, Set.mem_setOf_eq, obOuter]
    have hbc : basisCoords uS (Φ p - pS) = p := Φ.left_inv p
    rw [hbc]
  let ab : Fin n → ℝ × ℝ := fun i => Φ.symm (((d i : ℝ) / L) • pS + v i)
  let a : Fin n → ℝ := fun i => (ab i).1
  let b : Fin n → ℝ := fun i => (ab i).2
  have hT_pre : ∀ i : Fin n, Φ ⁻¹' (T i) = obTile a b d i := by
    intro i
    let c : ℝ := (d i : ℝ) / L
    have hc_ne : c ≠ 0 := div_ne_zero (by exact_mod_cast hd_nz i) hL.ne'
    have hab_eq : Φ (a i, b i) = c • pS + v i := Φ.apply_symm_apply _
    have hΦ_aff : ∀ q : ℝ × ℝ, c • Φ q + v i = Φ (a i + c * q.1, b i + c * q.2) := by
      intro q
      have h1 : Φ (a i, b i) = pS + a i • uS + b i • R60 uS := rfl
      have h2 : Φ (a i + c * q.1, b i + c * q.2) = pS + (a i + c * q.1) • uS + (b i + c * q.2) • R60 uS := rfl
      have h3 : Φ q = pS + q.1 • uS + q.2 • R60 uS := rfl
      rw [h2, h3, smul_add, smul_add, smul_smul, smul_smul, add_smul, add_smul]
      calc c • pS + (c * q.1) • uS + (c * q.2) • R60 uS + v i
          = (c • pS + v i) + (c * q.1) • uS + (c * q.2) • R60 uS := by abel
        _ = (pS + a i • uS + b i • R60 uS) + (c * q.1) • uS + (c * q.2) • R60 uS := by rw [← hab_eq, h1]
        _ = pS + (a i • uS + (c * q.1) • uS) + (b i • R60 uS + (c * q.2) • R60 uS) := by abel
    ext p
    simp only [Set.mem_preimage, hT_img i, Set.mem_image]
    have hiff1 : (∃ x ∈ S, c • x + v i = Φ p) ↔
        (∃ q ∈ obOuter L, a i + c * q.1 = p.1 ∧ b i + c * q.2 = p.2) := by
      constructor
      · rintro ⟨x, hx, hxe⟩
        refine ⟨Φ.symm x, ?_, ?_⟩
        · rw [← hS_pre]; simpa using hx
        · have hΦx : Φ (Φ.symm x) = x := Φ.apply_symm_apply x
          rw [← hΦx, hΦ_aff] at hxe
          have hpq := Φ.injective hxe
          exact ⟨congrArg Prod.fst hpq, congrArg Prod.snd hpq⟩
      · rintro ⟨q, hq, hq1, hq2⟩
        refine ⟨Φ q, ?_, ?_⟩
        · rw [← hS_pre] at hq; exact hq
        · rw [hΦ_aff]; congr 1; exact Prod.ext hq1 hq2
    rw [hiff1]
    have hiff2 : (∃ q ∈ obOuter L, a i + c * q.1 = p.1 ∧ b i + c * q.2 = p.2) ↔
        0 ≤ (p.1 - a i) / c ∧ 0 ≤ (p.2 - b i) / c ∧ (p.1 - a i) / c + (p.2 - b i) / c ≤ L := by
      constructor
      · rintro ⟨q, ⟨hq1, hq2, hq3⟩, he1, he2⟩
        have h1 : (p.1 - a i) / c = q.1 := by field_simp [hc_ne]; linarith
        have h2 : (p.2 - b i) / c = q.2 := by field_simp [hc_ne]; linarith
        rw [h1, h2]; exact ⟨hq1, hq2, hq3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨((p.1 - a i) / c, (p.2 - b i) / c), ⟨h1, h2, h3⟩, ?_, ?_⟩
        · field_simp [hc_ne]; ring
        · field_simp [hc_ne]; ring
    rw [hiff2]
    unfold obTile
    have hcL : c * L = (d i : ℝ) := div_mul_cancel₀ (d i : ℝ) hL.ne'
    by_cases hpos : 0 < d i
    · have hc_pos : 0 < c := div_pos (by exact_mod_cast hpos) hL
      simp only [if_pos hpos, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hm1 : 0 ≤ p.1 - a i := by
          have := mul_nonneg h1 hc_pos.le; rwa [div_mul_cancel₀ _ hc_ne] at this
        have hm2 : 0 ≤ p.2 - b i := by
          have := mul_nonneg h2 hc_pos.le; rwa [div_mul_cancel₀ _ hc_ne] at this
        have hm3 : (p.1 - a i) + (p.2 - b i) ≤ c * L := by
          have := mul_le_mul_of_nonneg_left h3 hc_pos.le
          rw [mul_add, mul_div_cancel₀ _ hc_ne, mul_div_cancel₀ _ hc_ne] at this; exact this
        exact ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨div_nonneg (by linarith) hc_pos.le, div_nonneg (by linarith) hc_pos.le, ?_⟩
        rw [← add_div, div_le_iff₀ hc_pos]; linarith
    · have hd_neg : (d i : ℝ) < 0 := by have := hd_nz i; exact_mod_cast (show d i < 0 by omega)
      have hc_neg : c < 0 := div_neg_of_neg_of_pos hd_neg hL
      simp only [if_neg hpos, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hm1 : p.1 - a i ≤ 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos h1 hc_neg.le; rwa [div_mul_cancel₀ _ hc_ne] at this
        have hm2 : p.2 - b i ≤ 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos h2 hc_neg.le; rwa [div_mul_cancel₀ _ hc_ne] at this
        have hm3 : c * L ≤ (p.1 - a i) + (p.2 - b i) := by
          have := mul_le_mul_of_nonpos_left h3 hc_neg.le
          rw [mul_add, mul_div_cancel₀ _ hc_ne, mul_div_cancel₀ _ hc_ne] at this; exact this
        exact ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨div_nonneg_of_nonpos (by linarith) hc_neg.le, div_nonneg_of_nonpos (by linarith) hc_neg.le, ?_⟩
        rw [← add_div, div_le_iff_of_neg hc_neg]; linarith
  refine ⟨⟨L, hL, a, b, d, hd_nz, hd_inj, ?_, ?_⟩⟩
  · calc (⋃ i, obTile a b d i)
        = ⋃ i, Φ ⁻¹' (T i) := by simp_rw [hT_pre]
      _ = Φ ⁻¹' (⋃ i, T i) := (Set.preimage_iUnion).symm
      _ = Φ ⁻¹' S := by rw [hcover]
      _ = obOuter L := hS_pre
  · intro i j hij
    rw [← hT_pre i, ← hT_pre j, ← Φ.preimage_interior, ← Φ.preimage_interior]
    exact (hdisj i j hij).preimage Φ

end OMA.P_oeis_a290653_Bridge

-- IntervalCover
/-! Length additivity for horizontal sections of triangles in oblique coordinates. -/

namespace TriangleHeight

open MeasureTheory Set

/-- Closed intervals may be empty, singletons, or share endpoints. Removing
all endpoints preserves length and makes the open intervals disjoint. -/
theorem interval_cover_length {n : ℕ} (l r : Fin n → ℝ) (a b : ℝ)
    (cover : (⋃ i, Icc (l i) (r i)) = Icc a b)
    (apart : Pairwise (fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j)))) :
    (∑ i, max (r i - l i) 0) = max (b - a) 0 := by
  have same : (⋃ i, Ioo (l i) (r i)) =ᵐ[volume] (⋃ i, Icc (l i) (r i)) :=
    Filter.EventuallyEq.iUnion (fun _ => Ioo_ae_eq_Icc)
  rw [← Real.volume_real_Icc, ← cover, ← measureReal_congr same,
    measureReal_iUnion_fintype apart (fun _ => measurableSet_Ioo)
      (fun _ => by simp [Real.volume_Ioo])]
  simp only [Real.volume_real_Ioo]

/-- A signed equilateral triangle in coordinates with axes at sixty degrees. -/
def tile (x y d : ℝ) : Set (ℝ × ℝ) :=
  {p | if 0 < d then x ≤ p.1 ∧ y ≤ p.2 ∧ p.1 + p.2 ≤ x + y + d
       else p.1 ≤ x ∧ p.2 ≤ y ∧ x + y + d ≤ p.1 + p.2}

private theorem strict_interior (x y d : ℝ) (p : ℝ × ℝ)
    (h : if 0 < d then x < p.1 ∧ y < p.2 ∧ p.1 + p.2 < x + y + d
         else p.1 < x ∧ p.2 < y ∧ x + y + d < p.1 + p.2) :
    p ∈ interior (tile x y d) := by
  by_cases hd : 0 < d
  · rw [if_pos hd] at h
    have ho : IsOpen {q : ℝ × ℝ | x < q.1 ∧ y < q.2 ∧ q.1 + q.2 < x + y + d} :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
    refine interior_maximal ?_ ho h
    intro q hq
    exact (if_pos hd).mpr ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
  · rw [if_neg hd] at h
    have ho : IsOpen {q : ℝ × ℝ | q.1 < x ∧ q.2 < y ∧ x + y + d < q.1 + q.2} :=
      (isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_snd continuous_const).inter
          (isOpen_lt continuous_const (continuous_fst.add continuous_snd)))
    refine interior_maximal ?_ ho h
    intro q hq
    exact (if_neg hd).mpr ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩

/-- Away from the base, points strictly between the slice endpoints lie in
the planar interior. A reversed endpoint pair represents an empty section. -/
private theorem section_interval (x y d t : ℝ) (hy : t ≠ y) :
    ∃ l r : ℝ, (fun u : ℝ => (u,t)) ⁻¹' tile x y d = Icc l r ∧
      (∀ u ∈ Ioo l r, (u,t) ∈ interior (tile x y d)) ∧
      max (r-l) 0 =
        (if min (y+d) y < t ∧ t < max (y+d) y then |y+d-t| else 0) := by
  by_cases hd : 0 < d
  · rw [min_eq_right (by linarith : y ≤ y+d), max_eq_left (by linarith : y ≤ y+d)]
    rcases lt_or_gt_of_ne hy with ht|ht
    · refine ⟨1, 0, ?_, by simp, ?_⟩
      · ext u
        simp [tile, hd, not_le.mpr ht]
      · simp [not_lt.mpr ht.le]
    · refine ⟨x, x+y+d-t, ?_, ?_, ?_⟩
      · ext u
        simp only [mem_preimage, tile, mem_ofPred_eq, if_pos hd, ht.le, true_and, mem_Icc]
        exact and_congr_right fun _ => le_sub_iff_add_le.symm
      · intro u hu
        apply strict_interior
        rw [if_pos hd]
        exact ⟨hu.1, ht, lt_sub_iff_add_lt.mp hu.2⟩
      · by_cases ha : t < y+d
        · rw [if_pos ⟨ht,ha⟩, abs_of_pos (by linarith), max_eq_left (by linarith)]
          linarith
        · rw [if_neg (fun h => ha h.2), max_eq_right (by linarith)]
  · rw [min_eq_left (by linarith : y+d ≤ y), max_eq_right (by linarith : y+d ≤ y)]
    rcases lt_or_gt_of_ne hy with ht|ht
    · refine ⟨x+y+d-t, x, ?_, ?_, ?_⟩
      · ext u
        simp only [mem_preimage, tile, mem_ofPred_eq, if_neg hd, ht.le, true_and, mem_Icc,
          sub_le_iff_le_add]
        exact and_comm
      · intro u hu
        apply strict_interior
        rw [if_neg hd]
        exact ⟨hu.2, ht, sub_lt_iff_lt_add.mp hu.1⟩
      · by_cases ha : y+d < t
        · rw [if_pos ⟨ha,ht⟩, abs_of_neg (by linarith), max_eq_left (by linarith)]
          linarith
        · rw [if_neg (fun h => ha h.1), max_eq_right (by linarith)]
    · refine ⟨1, 0, ?_, by simp, ?_⟩
      · ext u
        simp [tile, hd, not_le.mpr ht]
      · simp [not_lt.mpr ht.le]

/-- A genuine tiling gives the ordinary interval identity required by
`balances_of_intervals` on every horizontal line avoiding endpoint levels. -/
theorem tile_slices {n : ℕ} (x y d : Fin n → ℝ) (L : ℝ) (hL : 0 < L)
    (cover : (⋃ i, tile (x i) (y i) (d i)) = tile 0 0 L)
    (apart : Pairwise (fun i j => Disjoint (interior (tile (x i) (y i) (d i)))
      (interior (tile (x j) (y j) (d j)))))
    (t : ℝ) (ht0 : t ≠ 0) (_htL : t ≠ L) (ht : ∀ i, t ≠ y i ∧ t ≠ y i + d i) :
    (∑ i, if min (y i + d i) (y i) < t ∧ t < max (y i + d i) (y i)
      then |y i + d i - t| else 0) = (if 0 < t ∧ t < L then L - t else 0) := by
  choose l r sec inside len using
    fun i => section_interval (x i) (y i) (d i) t (ht i).1
  obtain ⟨a,b,outer,_,length⟩ := section_interval 0 0 L t ht0
  have cov : (⋃ i, Icc (l i) (r i)) = Icc a b := by
    simp_rw [← sec, ← outer, ← cover, preimage_iUnion]
  have dis : Pairwise (fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun u hi hj =>
      Set.disjoint_left.mp (apart hij) (inside i u hi) (inside j u hj)
  simp_rw [← len]
  rw [interval_cover_length l r a b cov dis, length, zero_add, min_eq_right hL.le,
    max_eq_left hL.le]
  split_ifs with h
  · exact abs_of_pos (sub_pos.mpr h.2)
  · rfl

end TriangleHeight

-- Lattice
/-! Integer scaling of a balanced family of signed triangular profiles. -/

namespace TriangleHeight

/-- If every signed side is a multiple of a common scale, the outer length and
all base heights are multiples of the same scale. A lowest base outside the
lattice would have a descending edge by current balance. Its endpoint must
itself be a base by degree balance, contradicting minimality. -/
theorem lattice {n : ℕ} (b : Fin n → ℝ) (s : Fin n → ℤ) (L g : ℝ)
    (_hg : 0 < g) (hs : ∀ i, s i ≠ 0)
    (hm : ∀ i, ∃ z : ℤ, (s i : ℝ) = g * z)
    (h : ∀ c : ℝ,
      (∑ i, if b i = c then (s i : ℝ) else 0) = (if 0 = c then L else 0) ∧
      (∑ i, ((if b i + (s i : ℝ) = c then 1 else 0) -
        (if b i = c then 1 else 0) : ℝ)) =
        (if L = c then 1 else 0) - (if 0 = c then 1 else 0)) :
    (∃ z : ℤ, L = g * z) ∧ ∀ i, ∃ z : ℤ, b i = g * z := by
  classical
  -- Only additive closure is needed here. Positivity matters when dividing.
  choose v hv using hm
  have hL : ∃ z : ℤ, L = g * z := by
    refine ⟨∑ i, if b i = 0 then v i else 0, ?_⟩
    have hz := (h 0).1
    rw [if_pos rfl] at hz
    rw [← hz, Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : b i = 0 <;> simp [hi, hv i]
  refine ⟨hL, ?_⟩
  intro i
  by_contra hi
  let bad := Finset.univ.filter (fun j => ¬ ∃ z : ℤ, b j = g * z)
  obtain ⟨j, hj, least⟩ := Finset.exists_min_image bad b
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hj' := (Finset.mem_filter.mp hj).2
  have nj : 0 ≠ b j := fun e => hj' ⟨0, by simp [← e]⟩
  have down : ∃ k, b k = b j ∧ (s k : ℝ) < 0 := by
    by_contra hn
    have nonneg : ∀ k ∈ Finset.univ, 0 ≤ (if b k = b j then (s k : ℝ) else 0) := by
      intro k _
      split
      · rename_i e
        exact le_of_not_gt (fun lt => hn ⟨k, e, lt⟩)
      · exact le_rfl
    have flow := (h (b j)).1
    rw [if_neg nj] at flow
    have zero := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp flow j (Finset.mem_univ _)
    exact hs j (by simpa using zero)
  obtain ⟨k, hk, neg⟩ := down
  let u := b k + (s k : ℝ)
  have below : u < b j := by
    rw [← hk]
    exact add_lt_of_neg_right _ neg
  have outside : ¬ ∃ z : ℤ, u = g * z := by
    rintro ⟨z, hz⟩
    apply hj'
    refine ⟨z - v k, ?_⟩
    rw [Int.cast_sub, mul_sub, ← hz, ← hv k, ← hk]
    exact (add_sub_cancel_right _ _).symm
  have nu : 0 ≠ u := fun e => outside ⟨0, by simp [← e]⟩
  have nL : L ≠ u := fun e => outside (e ▸ hL)
  have noBase (m : Fin n) : b m ≠ u := by
    intro e
    have hm' : m ∈ bad := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [e]; exact outside⟩
    exact below.not_ge (e ▸ least m hm')
  have deg := (h u).2
  simp only [noBase, if_false, nL, nu, sub_zero] at deg
  have nonneg : ∀ m ∈ Finset.univ,
      0 ≤ (if b m + (s m : ℝ) = u then (1 : ℝ) else 0) := by
    intro m _
    split
    · exact zero_le_one
    · exact le_rfl
  have zero := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp deg k (Finset.mem_univ _)
  simp [u] at zero

end TriangleHeight

-- Primitive
namespace TriangleHeight

/-- Divide signed side lengths by the gcd of their magnitudes. Using the
same positive scale on all three axes preserves tile labels and orientation. -/
theorem primitive {n : ℕ} (hn : 0 < n) (s : Fin n → ℤ)
    (hinj : Function.Injective s) (hs : ∀ i, s i ≠ 0) :
    ∃ (g : ℝ) (p : Fin n → ℤ), 0 < g ∧ Function.Injective p ∧
      (∀ i, p i ≠ 0) ∧ Finset.univ.gcd (fun i => (p i).natAbs) = 1 ∧
      ∀ i, (s i : ℝ) = g * p i := by
  let f := fun i => (s i).natAbs
  let d := Finset.univ.gcd f
  have witness : ∃ i ∈ Finset.univ, f i ≠ 0 :=
    ⟨⟨0, hn⟩, Finset.mem_univ _, by simpa [f] using hs ⟨0, hn⟩⟩
  have hd : 0 < d := by
    obtain ⟨i, hi, ne⟩ := witness
    exact Nat.pos_of_ne_zero fun h => ne (Finset.gcd_eq_zero_iff.mp h i hi)
  have divides (i) : ∃ z : ℤ, s i = (d : ℤ) * z :=
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  choose p hp using divides
  refine ⟨d, p, by exact_mod_cast hd, ?_, ?_, ?_, ?_⟩
  · intro i j he
    apply hinj
    rw [hp i, hp j, he]
  · intro i he
    apply hs i
    rw [hp i, he, mul_zero]
  · apply Finset.extract_gcd' f _ witness
    intro i _
    change (s i).natAbs = d * (p i).natAbs
    rw [hp i, Int.natAbs_mul, Int.natAbs_natCast]
  · intro i
    rw [hp i, Int.cast_mul, Int.cast_natCast]

end TriangleHeight

-- WidthBalance
/-! Slice-width balance for a finite family of signed triangular profiles. -/

namespace TriangleHeight

/-- An affine function switched on immediately after a specified height. -/
noncomputable def ray (k u v t : ℝ) : ℝ := if k < t then u + (t - k) * v else 0

/-- An edge with base `b` and apex `a` contributes this unsigned slice length
at generic heights. A downward edge is permitted, with `a < b`. -/
noncomputable def width (b a t : ℝ) : ℝ := ray b (a - b) (-1) t + ray a 0 1 t

theorem width_eq_interval {b a t : ℝ} (hb : t ≠ b) (ha : t ≠ a) :
    width b a t = if min a b < t ∧ t < max a b then |a - t| else 0 := by
  unfold width ray
  rcases lt_trichotomy b t with hbt | e | htb
  · rcases lt_trichotomy a t with hat | e | hta
    · simp [hbt, hat, not_lt_of_ge (max_le hat.le hbt.le)]
    · exact (ha e.symm).elim
    · simp [hbt, hta.not_gt, min_eq_right (hbt.trans hta).le,
        max_eq_left (hbt.trans hta).le, hta, abs_of_pos (sub_pos.mpr hta)]
  · exact (hb e.symm).elim
  · rcases lt_trichotomy a t with hat | e | hta
    · simp [htb.not_gt, hat, min_eq_left (hat.trans htb).le,
        max_eq_right (hat.trans htb).le, htb, abs_of_neg (sub_neg.mpr hat)]
    · exact (ha e.symm).elim
    · simp [htb.not_gt, hta.not_gt, not_lt_of_ge (le_min hta.le htb.le)]

/-- A common neighborhood of c avoiding every distinct event in a finite set. -/
private theorem gap (K : Finset ℝ) (c : ℝ) :
    ∃ h : ℝ, 0 < h ∧ ∀ k ∈ K, k < c - 2*h ∨ k = c ∨ c + 2*h < k := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert k K hk ih =>
    obtain ⟨h, hh, hK⟩ := ih
    by_cases eq : k = c
    · exact ⟨h, hh, by simpa [Finset.forall_mem_insert, eq] using hK⟩
    let d := min h (|k-c|/3)
    have hkc : 0 < |k-c| := abs_pos.mpr (sub_ne_zero.mpr eq)
    have hd : 0 < d := lt_min hh (by positivity)
    have dh : d ≤ h := min_le_left _ _
    have dk : d ≤ |k-c|/3 := min_le_right _ _
    refine ⟨d, hd, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · rcases lt_or_gt_of_ne eq with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt)] at dk
        left; linarith
      · rw [abs_of_pos (sub_pos.mpr hgt)] at dk
        right; right; linarith
    · rcases hK q hq with hl | he | hr
      · left; linarith
      · exact Or.inr (Or.inl he)
      · right; right; linarith

/-- A linear combination of the four nearby sample values extracts α times the
right-minus-left value and βh times the right-minus-left slope of an affine germ. -/
private def probe (c h α β : ℝ) (f : ℝ → ℝ) : ℝ :=
  (2*α-β)*f (c+h) + (β-α)*f (c+2*h) - (2*α+β)*f (c-h) + (α+β)*f (c-2*h)

private theorem probe_ray {k c h : ℝ} (hh : 0 < h)
    (hk : k < c - 2*h ∨ k = c ∨ c + 2*h < k) (α β u v : ℝ) :
    probe c h α β (ray k u v) = if k = c then α*u+β*h*v else 0 := by
  rcases hk with hl | he | hr
  · have h1 : k < c+h := by linarith
    have h2 : k < c+2*h := by linarith
    have h3 : k < c-h := by linarith
    have h4 : k ≠ c := by linarith
    simp [probe, ray, hl, h1, h2, h3, h4]
    ring
  · subst k
    simp [probe, ray, show c < c+h by linarith, show c < c+2*h by linarith,
      show ¬c < c-h by linarith, show ¬c < c-2*h by linarith]
    ring
  · have h1 : ¬k < c+h := by linarith
    have h2 : ¬k < c+2*h := by linarith
    have h3 : ¬k < c-h := by linarith
    have h4 : ¬k < c-2*h := by linarith
    have h5 : k ≠ c := by linarith
    simp [probe, ray, h1, h2, h3, h4, h5]

private theorem probe_width {b a c h : ℝ} (hh : 0 < h)
    (hb : b < c-2*h ∨ b=c ∨ c+2*h < b) (ha : a < c-2*h ∨ a=c ∨ c+2*h < a)
    (α β : ℝ) :
    probe c h α β (width b a) =
      (if b=c then α*(a-b)-β*h else 0) + (if a=c then β*h else 0) := by
  have split : probe c h α β (width b a) =
      probe c h α β (ray b (a-b) (-1)) + probe c h α β (ray a 0 1) := by
    unfold probe width
    ring
  rw [split, probe_ray hh hb, probe_ray hh ha]
  simp [sub_eq_add_neg]

private theorem probe_sum {ι : Type*} (I : Finset ι) (F : ι → ℝ → ℝ) (c h α β : ℝ) :
    probe c h α β (fun t => ∑ i ∈ I, F i t) = ∑ i ∈ I, probe c h α β (F i) := by
  simp [probe, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- A generic slice identity with the outer triangle implies both the signed
outgoing-current and apex-minus-base degree balances at *every* real height. -/
theorem balances {ι : Type*} (I : Finset ι) (b a : ι → ℝ) (L : ℝ)
    (ht : ∀ t : ℝ, t ≠ 0 → t ≠ L → (∀ i ∈ I, t ≠ b i ∧ t ≠ a i) →
        ∑ i ∈ I, width (b i) (a i) t = width 0 L t) (c : ℝ) :
    (∑ i ∈ I, if b i = c then a i - b i else 0) = (if 0 = c then L else 0) ∧
    (∑ i ∈ I, ((if a i = c then 1 else 0) - (if b i = c then 1 else 0) : ℝ)) =
      (if L = c then 1 else 0) - (if 0 = c then 1 else 0) := by
  classical
  let K := insert 0 (insert L (I.image b ∪ I.image a))
  obtain ⟨h, hh, hK⟩ := gap K c
  have h0 : (0:ℝ) ∈ K := by simp [K]
  have hL : L ∈ K := by simp [K]
  have hb (i) (hi : i ∈ I) : b i ∈ K := by simp [K, Finset.mem_image_of_mem b hi]
  have ha (i) (hi : i ∈ I) : a i ∈ K := by simp [K, Finset.mem_image_of_mem a hi]
  have spec (t : ℝ) (t1 : c - 2*h ≤ t) (t2 : t ≤ c + 2*h) (nt : t ≠ c) :
      ∑ i ∈ I, width (b i) (a i) t = width 0 L t := by
    have avoid (k) (hk : k ∈ K) : t ≠ k := by
      rcases hK k hk with lo | rfl | hi
      · linarith
      · exact nt
      · linarith
    exact ht t (avoid _ h0) (avoid _ hL) (fun i hi => ⟨avoid _ (hb i hi), avoid _ (ha i hi)⟩)
  have paired (α β : ℝ) :
      (∑ i ∈ I, ((if b i=c then α*(a i-b i)-β*h else 0) + (if a i=c then β*h else 0))) =
      (if 0=c then α*(L-0)-β*h else 0) + (if L=c then β*h else 0) := by
    have P : probe c h α β (fun t => ∑ i ∈ I, width (b i) (a i) t) =
        probe c h α β (width 0 L) := by
      dsimp only [probe]
      rw [spec (c+h) (by linarith) (by linarith) (by linarith),
          spec (c+2*h) (by linarith) (by linarith) (by linarith),
          spec (c-h) (by linarith) (by linarith) (by linarith),
          spec (c-2*h) (by linarith) (by linarith) (by linarith)]
    rw [probe_sum, probe_width hh (hK _ h0) (hK _ hL)] at P
    rw [← P]
    exact Finset.sum_congr rfl (fun i hi => (probe_width hh (hK _ (hb i hi)) (hK _ (ha i hi)) α β).symm)
  constructor
  · simpa using paired 1 0
  · have divide : h * (∑ i ∈ I, ((if a i=c then 1 else 0) - (if b i=c then 1 else 0) : ℝ)) =
        h * ((if L=c then 1 else 0) - (if (0:ℝ)=c then 1 else 0)) := by
      calc
        _ = ∑ i ∈ I, ((if b i=c then 0*(a i-b i)-1*h else 0) + (if a i=c then 1*h else 0)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          split_ifs <;> ring
        _ = _ := by
          rw [paired]
          split_ifs <;> ring
    exact mul_left_cancel₀ hh.ne' divide

/-- The same conservation laws stated directly for ordinary interval slices
of an outer triangle of positive side length. -/
theorem balances_of_intervals {ι : Type*} (I : Finset ι) (b a : ι → ℝ) {L : ℝ}
    (hL : 0 < L)
    (cover : ∀ t : ℝ, t ≠ 0 → t ≠ L → (∀ i ∈ I, t ≠ b i ∧ t ≠ a i) →
      (∑ i ∈ I, if min (a i) (b i) < t ∧ t < max (a i) (b i) then |a i - t| else 0) =
        (if 0 < t ∧ t < L then L - t else 0)) (c : ℝ) :
    (∑ i ∈ I, if b i = c then a i - b i else 0) = (if 0 = c then L else 0) ∧
    (∑ i ∈ I, ((if a i = c then 1 else 0) - (if b i = c then 1 else 0) : ℝ)) =
      (if L = c then 1 else 0) - (if 0 = c then 1 else 0) := by
  apply balances I b a L _ c
  intro t ht0 htL ht
  calc
    _ = ∑ i ∈ I, (if min (a i) (b i) < t ∧ t < max (a i) (b i)
          then |a i - t| else 0) := Finset.sum_congr rfl
            (fun i hi => width_eq_interval (ht i hi).1 (ht i hi).2)
    _ = _ := cover t ht0 htL ht
    _ = width 0 L t := by
      rw [width_eq_interval ht0 htL, min_eq_right hL.le, max_eq_left hL.le]
      split_ifs with ht'
      · exact (abs_of_pos (sub_pos.mpr ht'.2)).symm
      · rfl

end TriangleHeight

-- Normalize
namespace TriangleHeight

/-- Conservation at all real levels for a single axis. -/
def Balanced {n : ℕ} (L : ℝ) (s : Fin n → ℤ) (b : Fin n → ℝ) : Prop :=
  ∀ c : ℝ,
    (∑ i, if b i = c then (s i : ℝ) else 0) = (if 0 = c then L else 0) ∧
    (∑ i, ((if b i + (s i : ℝ) = c then 1 else 0) - (if b i = c then 1 else 0) : ℝ)) =
      (if L = c then 1 else 0) - (if 0 = c then 1 else 0)

private theorem descend {n : ℕ} {L g : ℝ} {s p a : Fin n → ℤ} {b : Fin n → ℝ}
    {m : ℤ} (hg : 0 < g) (hL : L = g * m)
    (hs : ∀ i, (s i : ℝ) = g * p i) (hb : ∀ i, b i = g * a i)
    (h : Balanced L s b) (t : ℤ) :
    (∑ i, if a i = t then p i else 0) = (if t = 0 then m else 0) ∧
    (∑ i, ((if a i + p i = t then (1 : ℤ) else 0) - (if a i = t then 1 else 0))) =
      (if t = m then 1 else 0) - (if t = 0 then 1 else 0) := by
  have eq (x y : ℤ) : (g * (x : ℝ) = g * (y : ℝ)) ↔ x = y := by
    rw [mul_right_inj' hg.ne', Int.cast_inj]
  have zero : ((0 : ℝ) = g * t) ↔ t = 0 := by simp [eq_comm, hg.ne']
  have top : (L = g * t) ↔ t = m := by rw [hL, eq, eq_comm]
  have base (i) : (b i = g * t) ↔ a i = t := by rw [hb, eq]
  have apex (i) : (b i + (s i : ℝ) = g * t) ↔ a i + p i = t := by
    rw [hb, hs, ← mul_add, ← Int.cast_add, eq]
  obtain ⟨flow, degree⟩ := h (g * t)
  simp only [base, apex, zero, top] at flow degree
  constructor
  · have r : (∑ i, if a i = t then (p i : ℝ) else 0) =
        (if t = 0 then (m : ℝ) else 0) := by
      apply mul_left_cancel₀ hg.ne'
      rw [Finset.mul_sum]
      simpa only [hs, hL, mul_ite, mul_zero] using flow
    exact_mod_cast r
  · exact_mod_cast degree

/-- All axes use the same gcd, so the equation coupling each tile's three
base levels survives the passage to primitive integer coordinates. -/
theorem normalize {n : ℕ} (hn : 0 < n) (L : ℝ) (s : Fin n → ℤ)
    (b : Fin 3 → Fin n → ℝ) (hL : 0 < L) (inj : Function.Injective s)
    (nz : ∀ i, s i ≠ 0)
    (sum : ∀ i, b 0 i + b 1 i + b 2 i + (s i : ℝ) = L)
    (axes : ∀ k, (∀ i, 0 ≤ b k i ∧ b k i ≤ L ∧
      0 ≤ b k i + (s i : ℝ) ∧ b k i + (s i : ℝ) ≤ L) ∧ Balanced L s (b k)) :
    ∃ (M : ℕ) (p : Fin n → ℤ) (a : Fin 3 → Fin n → ℤ),
    0 < M ∧ Function.Injective p ∧ (∀ i, p i ≠ 0) ∧
    Finset.univ.gcd (fun i => (p i).natAbs) = 1 ∧
    (∀ i, a 0 i + a 1 i + a 2 i + p i = (M : ℤ)) ∧
    ∀ k, (∀ i, 0 ≤ a k i ∧ a k i ≤ (M : ℤ) ∧
      0 ≤ a k i + p i ∧ a k i + p i ≤ (M : ℤ)) ∧
    (∀ t : ℤ,
      (∑ i, if a k i = t then p i else 0) = (if t = 0 then (M : ℤ) else 0) ∧
      (∑ i, ((if a k i + p i = t then (1 : ℤ) else 0) -
        (if a k i = t then (1 : ℤ) else 0))) =
        (if t = (M : ℤ) then 1 else 0) - (if t = 0 then 1 else 0)) := by
  obtain ⟨g, p, hg, pinj, pnz, gcd, hs⟩ := primitive hn s inj nz
  have lat (k : Fin 3) := lattice (b k) s L g hg nz (fun i => ⟨p i, hs i⟩) (axes k).2
  obtain ⟨m, hm⟩ := (lat 0).1
  choose a ha using fun k => (lat k).2
  have mpos : 0 < m := by
    have hp : 0 < (m : ℝ) := pos_of_mul_pos_right (hm ▸ hL) hg.le
    exact_mod_cast hp
  refine ⟨m.toNat, p, a, by omega, pinj, pnz, gcd, ?_, ?_⟩
  · intro i
    rw [Int.toNat_of_nonneg mpos.le]
    have e := sum i
    rw [ha, ha, ha, hs, hm, ← mul_add, ← mul_add, ← mul_add] at e
    exact_mod_cast mul_left_cancel₀ hg.ne' e
  · intro k
    simp only [Int.toNat_of_nonneg mpos.le]
    refine ⟨?_, descend hg hm hs (ha k) (axes k).2⟩
    intro i
    have bounds := (axes k).1 i
    rw [ha, hs, hm, ← mul_add] at bounds
    have nonneg (x : ℝ) (hx : 0 ≤ g * x) : 0 ≤ x :=
      nonneg_of_mul_nonneg_right hx hg
    have r := And.intro (nonneg _ bounds.1)
      (And.intro ((mul_le_mul_iff_right₀ hg).mp bounds.2.1)
        (And.intro (nonneg _ bounds.2.2.1) ((mul_le_mul_iff_right₀ hg).mp bounds.2.2.2)))
    exact_mod_cast r

end TriangleHeight

-- Axes
/-! Rotate the oblique coordinates to apply horizontal slice balance three times. -/

namespace TriangleHeight

open Set

/-- Inverse coordinate change from (y,z) to (x,y), where x+y+z=L. -/
private def back (L : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (L - p.1 - p.2, p.1)
  invFun p := (p.2, L - p.1 - p.2)
  left_inv := by rintro ⟨u,v⟩; apply Prod.ext <;> dsimp; ring
  right_inv := by rintro ⟨u,v⟩; apply Prod.ext <;> dsimp; ring
  continuous_toFun := ((continuous_const.sub continuous_fst).sub continuous_snd).prodMk continuous_fst
  continuous_invFun := continuous_snd.prodMk ((continuous_const.sub continuous_fst).sub continuous_snd)

private theorem cycle_tile (L x y z d : ℝ) (sum : x+y+z+d=L) :
    (back L) ⁻¹' tile x y d = tile y z d := by
  ext ⟨u,v⟩
  change (L-u-v,u) ∈ tile x y d ↔ (u,v) ∈ tile y z d
  unfold tile
  simp only [mem_ofPred_eq]
  split_ifs <;> constructor <;> rintro ⟨a,b,c⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

private theorem cycle_cover {n : ℕ} (x y z d : Fin n → ℝ) (L : ℝ)
    (sum : ∀ i, x i + y i + z i + d i = L)
    (cover : (⋃ i, tile (x i) (y i) (d i)) = tile 0 0 L)
    (apart : Pairwise (fun i j => Disjoint (interior (tile (x i) (y i) (d i)))
      (interior (tile (x j) (y j) (d j))))) :
    (⋃ i, tile (y i) (z i) (d i)) = tile 0 0 L ∧
    Pairwise (fun i j => Disjoint (interior (tile (y i) (z i) (d i)))
      (interior (tile (y j) (z j) (d j)))) := by
  have one (i) := cycle_tile L (x i) (y i) (z i) (d i) (sum i)
  constructor
  · simp_rw [← one, ← preimage_iUnion, cover]
    exact cycle_tile L 0 0 0 L (by ring)
  · intro i j hij
    rw [← one, ← one, ← Homeomorph.preimage_interior, ← Homeomorph.preimage_interior]
    exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp (apart hij) hi hj

private theorem horizontal {n : ℕ} (x y : Fin n → ℝ) (s : Fin n → ℤ) (L : ℝ)
    (hL : 0 < L)
    (cover : (⋃ i, tile (x i) (y i) (s i : ℝ)) = tile 0 0 L)
    (apart : Pairwise (fun i j => Disjoint (interior (tile (x i) (y i) (s i : ℝ)))
      (interior (tile (x j) (y j) (s j : ℝ))))) :
    (∀ i, 0 ≤ y i ∧ y i ≤ L ∧ 0 ≤ y i + (s i : ℝ) ∧ y i + (s i : ℝ) ≤ L) ∧
    Balanced L s y := by
  constructor
  · intro i
    have bound (v : ℝ) (hv : (x i,v) ∈ tile (x i) (y i) (s i : ℝ)) :
        0 ≤ v ∧ v ≤ L := by
      have mem : (x i,v) ∈ tile 0 0 L := cover ▸ mem_iUnion.mpr ⟨i,hv⟩
      simp only [tile, mem_ofPred_eq, if_pos hL] at mem
      exact ⟨mem.2.1, by linarith [mem.1, mem.2.2]⟩
    have base := bound (y i) (by
      simp only [tile, mem_ofPred_eq]
      split_ifs <;> refine ⟨?_,?_,?_⟩ <;> linarith)
    have apex := bound (y i + (s i : ℝ)) (by
      simp only [tile, mem_ofPred_eq]
      split_ifs <;> refine ⟨?_,?_,?_⟩ <;> linarith)
    exact ⟨base.1, base.2, apex⟩
  · intro c
    have slices := tile_slices x y (fun i => (s i : ℝ)) L hL cover apart
    have h := balances_of_intervals Finset.univ y (fun i => y i + (s i : ℝ)) hL
      (fun t ht ht' avoid => slices t ht ht' (fun i => avoid i (Finset.mem_univ i))) c
    simpa only [add_sub_cancel_left] using h

/-- Every aligned tiling yields three balanced profiles with the same signed
length vector. Their base coordinates sum to the outer side minus the tile side. -/
theorem three_axes {n : ℕ} (x y : Fin n → ℝ) (s : Fin n → ℤ) (L : ℝ) (hL : 0 < L)
    (cover : (⋃ i, tile (x i) (y i) (s i : ℝ)) = tile 0 0 L)
    (apart : Pairwise (fun i j => Disjoint (interior (tile (x i) (y i) (s i : ℝ)))
      (interior (tile (x j) (y j) (s j : ℝ))))) :
    ∃ b : Fin 3 → Fin n → ℝ, (∀ i, b 0 i + b 1 i + b 2 i + (s i : ℝ) = L) ∧
      ∀ k, (∀ i, 0 ≤ b k i ∧ b k i ≤ L ∧
        0 ≤ b k i + (s i : ℝ) ∧ b k i + (s i : ℝ) ≤ L) ∧ Balanced L s (b k) := by
  let z := fun i => L - x i - y i - (s i : ℝ)
  let d := fun i => (s i : ℝ)
  have sum (i) : x i + y i + z i + d i = L := by dsimp [z,d]; ring
  obtain ⟨c₁,a₁⟩ := cycle_cover x y z d L sum cover apart
  obtain ⟨c₂,a₂⟩ := cycle_cover y z x d L (fun i => by linarith [sum i]) c₁ a₁
  refine ⟨![x,y,z], sum, ?_⟩
  intro k
  fin_cases k
  · exact horizontal z x s L hL c₂ a₂
  · exact horizontal x y s L hL cover apart
  · exact horizontal y z s L hL c₁ a₁

end TriangleHeight

-- R2H1
/-! Combine the oblique chart from @queelius (see Alignment.lean) with the
three slice identities and primitive normalization. -/

namespace TriangleHeight
open OMA.P_oeis_a290653_Part3A OMA.P_oeis_a290653_Bridge

private theorem same_tile {n : ℕ} (D : ObliqueDissection n) (i : Fin n) :
    tile (D.a i) (D.b i) (D.d i : ℝ) = obTile D.a D.b D.d i := by
  ext p
  by_cases h : 0 < D.d i <;> simp [tile, obTile, h]

theorem euclidean_profiles :
  ∀ n : ℕ, 2 ≤ n → n ≤ 14 → OMA.S_oeis_a290653.HasPerfectDissection n →
    ∃ (L : ℕ) (s : Fin n → ℤ) (b : Fin 3 → Fin n → ℤ),
    0 < L ∧ Function.Injective s ∧ (∀ i, s i ≠ 0) ∧
    Finset.univ.gcd (fun i => (s i).natAbs) = 1 ∧
    (∀ i, b 0 i + b 1 i + b 2 i + s i = (L : ℤ)) ∧
    ∀ k, (∀ i, 0 ≤ b k i ∧ b k i ≤ (L : ℤ) ∧ 0 ≤ b k i + s i ∧ b k i + s i ≤ (L : ℤ)) ∧
    (∀ t : ℤ,
      (∑ i, if b k i = t then s i else 0) = (if t = 0 then (L : ℤ) else 0) ∧
      (∑ i, ((if b k i + s i = t then (1 : ℤ) else 0) -
        (if b k i = t then (1 : ℤ) else 0))) =
        (if t = (L : ℤ) then 1 else 0) - (if t = 0 then 1 else 0)) := by
  intro n hn _ dissection
  obtain ⟨D⟩ := hasPerfectDissection_to_oblique dissection
  have cover : (⋃ i, tile (D.a i) (D.b i) (D.d i : ℝ)) = tile 0 0 D.L := by
    simp_rw [same_tile D]
    rw [D.hcover]
    simp [obOuter, tile, D.hL]
  have apart : Pairwise (fun i j =>
      Disjoint (interior (tile (D.a i) (D.b i) (D.d i : ℝ)))
        (interior (tile (D.a j) (D.b j) (D.d j : ℝ)))) := by
    intro i j hij
    rw [same_tile D, same_tile D]
    exact D.hdisj i j hij
  obtain ⟨b, sum, axes⟩ := three_axes D.a D.b D.d D.L D.hL cover apart
  exact normalize (by omega) D.L D.d b D.hL D.hd_inj D.hd_nz sum axes

end TriangleHeight

-- Degrees
namespace TriangleHeight.Encoding

variable {n : ℕ}

def outgoing (b : Fin n → ℤ) (t : ℤ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => b i = t)

def incoming (s b : Fin n → ℤ) (t : ℤ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => b i + s i = t)

def neighbors (s b : Fin n → ℤ) (t : ℤ) : Finset ℤ :=
  (outgoing b t).image (fun i => b i + s i)

def interiorLevels (L : ℤ) (s b : Fin n → ℤ) : Finset ℤ :=
  ((Finset.univ.image b) ∪ (Finset.univ.image (fun i => b i+s i))).filter
    (fun t => t≠0 ∧ t≠L)

/-- Exactly the two integer balance equalities in the A290653 R2.H2 input. -/
def Conserves (L : ℤ) (s b : Fin n → ℤ) : Prop :=
  ∀ t : ℤ, (∑ i, if b i=t then s i else 0) = (if t=0 then L else 0) ∧
    (∑ i, ((if b i+s i=t then (1:ℤ) else 0)-(if b i=t then (1:ℤ) else 0))) =
      (if t=L then 1 else 0)-(if t=0 then 1 else 0)

@[simp] theorem mem_outgoing {b : Fin n → ℤ} {t : ℤ} {i : Fin n} :
    i∈outgoing b t ↔ b i=t := by simp [outgoing]

@[simp] theorem mem_incoming {s b : Fin n → ℤ} {t : ℤ} {i : Fin n} :
    i∈incoming s b t ↔ b i+s i=t := by simp [incoming]

theorem no_parallel {s b : Fin n → ℤ} (unique : Function.Injective s) {t : ℤ} :
    Set.InjOn (fun i => b i+s i) (↑(outgoing b t) : Set (Fin n)) := by
  intro i hi j hj eq
  have bi := mem_outgoing.mp hi
  have bj := mem_outgoing.mp hj
  apply unique
  change b i+s i = b j+s j at eq
  rw [bi,bj] at eq
  exact add_left_cancel eq

theorem card_neighbors (s b : Fin n → ℤ) (unique : Function.Injective s) (t : ℤ) :
    (neighbors s b t).card = (outgoing b t).card :=
  Finset.card_image_of_injOn (no_parallel unique)

theorem neighbor_cases {L t y : ℤ} {s b : Fin n → ℤ} (hy : y∈neighbors s b t) :
    y=0 ∨ y=L ∨ y∈interiorLevels L s b := by
  by_cases z : y=0
  · exact Or.inl z
  by_cases q : y=L
  · exact Or.inr (Or.inl q)
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)), z, q⟩))

theorem vertex_current {L : ℤ} {s b : Fin n → ℤ} (laws : Conserves L s b) (t : ℤ) :
    (∑ i ∈ outgoing b t, s i) = if t=0 then L else 0 := by
  simpa only [outgoing, Finset.sum_filter] using (laws t).1

private theorem indicator_card (f : Fin n → ℤ) (t : ℤ) :
    (∑ i, if f i=t then (1:ℤ) else 0) =
      ((Finset.univ.filter (fun i => f i=t)).card : ℤ) := by
  rw [← Finset.sum_filter]
  simp

theorem vertex_balance {L : ℤ} {s b : Fin n → ℤ} (laws : Conserves L s b) (t : ℤ) :
    ((incoming s b t).card:ℤ) - (outgoing b t).card =
      (if t=L then 1 else 0) - (if t=0 then 1 else 0) := by
  have h := (laws t).2
  rw [Finset.sum_sub_distrib, indicator_card (fun i => b i+s i) t, indicator_card b t] at h
  exact h

theorem interior_outgoing {L t : ℤ} {s b : Fin n → ℤ} (laws : Conserves L s b)
    (ht : t∈interiorLevels L s b) : (outgoing b t).Nonempty := by
  obtain ⟨occupied, h0, hL⟩ := Finset.mem_filter.mp ht
  rcases Finset.mem_union.mp occupied with base | apex
  · obtain ⟨i, _, eq⟩ := Finset.mem_image.mp base
    exact ⟨i, mem_outgoing.mpr eq⟩
  · obtain ⟨i, _, eq⟩ := Finset.mem_image.mp apex
    have non := Finset.card_pos.mpr (show (incoming s b t).Nonempty from ⟨i, mem_incoming.mpr eq⟩)
    have bal := vertex_balance laws t
    simp only [if_neg hL, if_neg h0, sub_zero] at bal
    apply Finset.card_pos.mp
    omega

theorem interior_steps {L t : ℤ} {s b : Fin n → ℤ} (nz : ∀ i, s i≠0)
    (laws : Conserves L s b) (ht : t∈interiorLevels L s b) :
    (∃ i∈outgoing b t, 0 < s i) ∧ (∃ i∈outgoing b t, s i<0) := by
  obtain ⟨i,hi⟩ := interior_outgoing laws ht
  have zero := vertex_current laws t
  rw [if_neg (Finset.mem_filter.mp ht).2.1] at zero
  constructor
  · exact Finset.exists_pos_of_sum_zero_of_exists_nonzero s zero ⟨i,hi,nz i⟩
  · have nzero : (∑ j∈outgoing b t, -s j) = 0 := by simp [Finset.sum_neg_distrib, zero]
    obtain ⟨j,hj,pos⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero
      (fun k => -s k) nzero ⟨i, hi, neg_ne_zero.mpr (nz i)⟩
    exact ⟨j,hj, by simpa using pos⟩

theorem higher_neighbor {L t : ℤ} {s b : Fin n → ℤ} (nz : ∀ i, s i≠0)
    (laws : Conserves L s b) (ht : t∈interiorLevels L s b) :
    ∃ y∈neighbors s b t, t < y := by
  obtain ⟨i,hi,hpos⟩ := (interior_steps nz laws ht).1
  exact ⟨_, Finset.mem_image_of_mem (fun i => b i+s i) hi,
    by rw [mem_outgoing.mp hi]; omega⟩

theorem two_neighbors {L t : ℤ} {s b : Fin n → ℤ} (nz : ∀ i, s i≠0)
    (laws : Conserves L s b) (ht : t∈interiorLevels L s b) :
    2 ≤ (neighbors s b t).card := by
  obtain ⟨⟨i,hi,up⟩,⟨j,hj,down⟩⟩ := interior_steps nz laws ht
  apply Finset.one_lt_card.mpr
  refine ⟨_,Finset.mem_image_of_mem (fun i => b i+s i) hi,
    _,Finset.mem_image_of_mem (fun i => b i+s i) hj, ?_⟩
  rw [mem_outgoing.mp hi, mem_outgoing.mp hj]
  omega

/-- At least one base is at height zero. The total interior budget therefore
uses at most n−1 arcs even without a stronger lower bound on bottom degree. -/
theorem interior_budget {L : ℤ} {s b : Fin n → ℤ} (hL : 0 < L)
    (laws : Conserves L s b) :
    (∑ t∈interiorLevels L s b, (neighbors s b t).card) < n := by
  let V := interiorLevels L s b
  have bottom : (outgoing b 0).Nonempty := by
    by_contra! he
    have hh := vertex_current laws 0
    simp [he] at hh
    omega
  have zero_not : 0 ∉ V := by simp [V,interiorLevels]
  have total : (∑ t∈insert 0 V, (outgoing b t).card) ≤ n := by
    unfold outgoing
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simpa using Finset.card_le_card (Finset.filter_subset (fun i => b i ∈ insert 0 V) Finset.univ)
  rw [Finset.sum_insert zero_not] at total
  have c := Finset.card_pos.mpr bottom
  have le : (∑ t∈V, (neighbors s b t).card) ≤ ∑ t∈V, (outgoing b t).card :=
    Finset.sum_le_sum (fun t _ => Finset.card_image_le)
  change (∑ t∈V, (neighbors s b t).card) < n
  omega

theorem degree_sum_bound {L : ℤ} {s b : Fin n → ℤ} (size : n ≤ 14)
    (hL : 0 < L) (laws : Conserves L s b) :
    (∑ t∈interiorLevels L s b, (neighbors s b t).card) ≤ 13 := by
  have h := interior_budget hL laws
  omega

theorem interior_card_le_six {L : ℤ} {s b : Fin n → ℤ} (size : n≤14) (hL : 0 < L)
    (nz : ∀ i, s i≠0) (laws : Conserves L s b) : (interiorLevels L s b).card ≤ 6 := by
  have degreeBound := degree_sum_bound size hL laws
  have low := Finset.sum_le_sum (s := interiorLevels L s b)
    (f := fun _ => 2) (g := fun t => (neighbors s b t).card)
    (fun t ht => two_neighbors nz laws ht)
  simp at low
  omega

end TriangleHeight.Encoding

-- OrderedBoundary
namespace TriangleHeight.Encoding

variable {n : ℕ}

def occupied (L : ℤ) (s b : Fin n → ℤ) : Finset ℤ :=
  insert 0 (insert L (Finset.univ.image b ∪ Finset.univ.image (fun i => b i+s i)))

theorem base_mem (L : ℤ) (s b : Fin n → ℤ) (i : Fin n) : b i∈occupied L s b := by
  simp [occupied, Finset.mem_image_of_mem b (Finset.mem_univ i)]

theorem apex_mem (L : ℤ) (s b : Fin n → ℤ) (i : Fin n) : b i+s i∈occupied L s b := by
  simp [occupied, Finset.mem_image_of_mem (fun j => b j+s j) (Finset.mem_univ i)]

private theorem collapse {K : Finset ℤ} (f v : Fin n → ℤ)
    (hk : ∀ i, f i∈K) (w : ℤ → ℤ) :
    (∑ t∈K, w t * ∑ i, (if f i=t then v i else 0)) = ∑ i, w (f i) * v i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [mul_ite, hk]

/-- Quadratic energy follows solely from the two exact directional conservation laws. -/
theorem squared_sides {L : ℤ} {s b : Fin n → ℤ} (laws : Conserves L s b) :
    (∑ i, s i ^ 2) = L^2 := by
  let K := occupied L s b
  have h0 : 0∈K := by simp [K,occupied]
  have hL : L∈K := by simp [K,occupied]
  have first : (∑ i, b i*s i) = 0 := by
    change (∑ i, id (b i)*s i) = 0
    rw [← collapse b s (K := K) (base_mem L s b) id]
    simp_rw [(laws _).1]
    simp [mul_ite, h0]
  have high : (∑ i, (b i+s i)^2) - (∑ i, b i^2) = L^2 := by
    have W := Finset.sum_congr (s₁ := K) rfl (fun t _ => congrArg (fun x : ℤ => t^2*x) (laws t).2)
    simp only [Finset.sum_sub_distrib, mul_sub] at W
    rw [collapse (fun i => b i+s i) (fun _ => 1) (apex_mem L s b) (fun t => t^2),
      collapse b (fun _ => 1) (base_mem L s b) (fun t => t^2)] at W
    simpa [Finset.sum_sub_distrib, mul_ite, h0, hL] using W
  have split : (∑ i, (b i+s i)^2) = (∑ i, b i^2) + 2*(∑ i, b i*s i) + ∑ i, s i^2 := by
    rw [Finset.mul_sum, ←Finset.sum_add_distrib, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  omega

theorem top_no_base {L : ℤ} {s b : Fin n → ℤ} (hL : 0 < L) (nz : ∀ i,s i≠0)
    (bounds : ∀ i, b i+s i ≤ L) (laws : Conserves L s b) : outgoing b L=∅ := by
  by_contra! he
  obtain ⟨i,hi⟩ := he
  have zero := vertex_current laws L
  rw [if_neg hL.ne'] at zero
  obtain ⟨j,hj,up⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero s zero ⟨i,hi,nz i⟩
  have base := mem_outgoing.mp hj
  have hb := bounds j
  omega

theorem bottom_two {L : ℤ} {s b : Fin n → ℤ} (hn : 2 ≤ n) (hL : 0 < L)
    (nz : ∀ i, s i≠0) (laws : Conserves L s b) : 2≤(outgoing b 0).card := by
  classical
  have c := vertex_current laws 0
  simp only [if_true] at c
  have ne : (outgoing b 0).Nonempty := by
    by_contra! hempty
    simp [hempty] at c
    omega
  obtain ⟨i, hi⟩ := ne
  by_contra! small
  have one : outgoing b 0={i} := by
    ext j
    simp only [Finset.mem_singleton]
    exact ⟨fun hj => Finset.card_le_one.mp (by omega : (outgoing b 0).card≤1) j hj i hi,
           fun e => e ▸ hi⟩
  rw [one, Finset.sum_singleton] at c
  have squares := squared_sides laws
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), c] at squares
  have rest : ∑ j∈Finset.univ.erase i, s j^2 = 0 := by omega
  obtain ⟨p, hp, q, hq, neq⟩ := Finset.one_lt_card.mp
    (show 1 < (Finset.univ : Finset (Fin n)).card by simpa using (show 1 < n by omega))
  have impossible (j : Fin n) (ji : j≠i) : False := by
    have hj : j∈Finset.univ.erase i := by simp [ji]
    have single := Finset.single_le_sum (f := fun k => s k^2) (fun k _ => sq_nonneg (s k)) hj
    rw [rest] at single
    have pos := sq_pos_of_ne_zero (nz j)
    omega
  by_cases ep : p=i
  · exact impossible q (fun eq => neq (ep.trans eq.symm))
  · exact impossible p ep

end TriangleHeight.Encoding

-- OrderedLabels
namespace TriangleHeight.Encoding

/-- Sorted, lossless integer labels of all occupied levels, with one labelled pair per edge. -/
structure Labels (n : ℕ) (L : ℤ) (s b : Fin n → ℤ) where
  m : ℕ
  enough : 2 ≤ m
  height : Fin m → ℤ
  strict : StrictMono height
  occupied_height (i) : height i ∈ occupied L s b
  first (i) : height i=0 ↔ i.val=0
  last (i) : height i=L ↔ i.val+1=m
  src : Fin n → Fin m
  dst : Fin n → Fin m
  base (e) : height (src e)=b e
  apex (e) : height (dst e)=b e+s e

theorem labels_exist {n : ℕ} {L : ℤ} {s b : Fin n → ℤ} (hL : 0 < L)
    (bounds : ∀e, 0 ≤ b e ∧ b e ≤ L ∧ 0 ≤ b e+s e ∧ b e+s e ≤ L) : Nonempty (Labels n L s b) := by
  classical
  let K := occupied L s b
  have h0 : (0:ℤ)∈K := by simp [K, occupied]
  have hT : L∈K := by simp [K, occupied]
  have size : 2 ≤ K.card := Finset.one_lt_card.mpr ⟨0,h0,L,hT,hL.ne⟩
  let iso := K.orderIsoOfFin rfl
  let u := fun i : Fin K.card => (iso i).val
  let idx := fun (t:ℤ) (ht:t∈K) => iso.symm ⟨t,ht⟩
  have eval (t:ℤ) (ht:t∈K) : u (idx t ht)=t := congrArg Subtype.val (iso.apply_symm_apply _)
  have asc : StrictMono u := fun _ _ h => iso.strictMono h
  have range (i : Fin K.card) : 0 ≤ u i ∧ u i ≤ L := by
    have mem := (iso i).property
    change u i ∈ occupied L s b at mem
    rcases Finset.mem_insert.mp mem with z | mem
    · omega
    rcases Finset.mem_insert.mp mem with z | mem
    · omega
    rcases Finset.mem_union.mp mem with mem|mem
    · obtain ⟨e,_,eq⟩ := Finset.mem_image.mp mem
      rw [←eq]
      exact ⟨(bounds e).1,(bounds e).2.1⟩
    · obtain ⟨e,_,eq⟩ := Finset.mem_image.mp mem
      rw [←eq]
      exact ⟨(bounds e).2.2.1,(bounds e).2.2.2⟩
  have minLabel (i : Fin K.card) (h : u i=0) : i.val=0 := by
    by_contra! ne
    let z : Fin K.card := ⟨0, by omega⟩
    have lt := asc (show z < i by change 0 < i.val; omega)
    have bd := (range z).1
    omega
  have maxLabel (i : Fin K.card) (h : u i=L) : i.val+1=K.card := by
    by_contra! ne
    have hi:=i.isLt
    let z : Fin K.card := ⟨i.val+1, by omega⟩
    have lt := asc (show i < z by change i.val < i.val+1; omega)
    have bd := (range z).2
    omega
  refine ⟨⟨K.card, size, u, asc, fun i => (iso i).property, ?_, ?_,
      (fun e => idx (b e) (base_mem L s b e)), (fun e => idx (b e+s e) (apex_mem L s b e)),
      (fun e => eval _ _), (fun e => eval _ _)⟩⟩
  · intro i
    refine ⟨minLabel i, fun hi => ?_⟩
    have eq : i=idx 0 h0 := Fin.ext (hi.trans (minLabel _ (eval 0 h0)).symm)
    rw [eq, eval]
  · intro i
    refine ⟨maxLabel i, fun hi => ?_⟩
    have mx := maxLabel _ (eval L hT)
    have eq : i=idx L hT := Fin.ext (by omega)
    rw [eq, eval]

namespace Labels

variable {n : ℕ} {L : ℤ} {s b : Fin n → ℤ} (X : Labels n L s b)

def Adj (i : Fin X.m) : Finset (Fin X.m) :=
  (outgoing b (X.height i)).image X.dst

theorem mem_adj {i j : Fin X.m} : j∈X.Adj i ↔ ∃ e, X.src e=i ∧ X.dst e=j := by
  constructor
  · intro h
    obtain ⟨e,he,eq⟩ := Finset.mem_image.mp h
    exact ⟨e,X.strict.injective ((X.base e).trans (mem_outgoing.mp he)),eq⟩
  · rintro ⟨e, rfl,rfl⟩
    exact Finset.mem_image_of_mem _ (mem_outgoing.mpr (X.base e).symm)

theorem adj_card (unique : Function.Injective s) (i : Fin X.m) :
    (X.Adj i).card=(outgoing b (X.height i)).card := by
  apply Finset.card_image_of_injOn
  intro a ha d hd eq
  apply no_parallel unique ha hd
  exact (X.apex a).symm.trans ((congrArg X.height eq).trans (X.apex d))

theorem no_loop (nz : ∀e,s e≠0) (i : Fin X.m) : i∉X.Adj i := by
  intro hh
  obtain ⟨e,he,hd⟩ := X.mem_adj.mp hh
  have eh := X.base e
  have ed := X.apex e
  rw [he] at eh
  rw [hd] at ed
  exact nz e (by omega)

theorem total_degree (unique : Function.Injective s) :
    (∑ i, (X.Adj i).card)=n := by
  calc
    _ = ∑ i : Fin X.m, (Finset.univ.filter (fun e => X.src e=i)).card := by
      apply Finset.sum_congr rfl
      intro i _
      rw [X.adj_card unique]
      congr 1
      ext e
      simp only [mem_outgoing,Finset.mem_filter,Finset.mem_univ,true_and]
      rw [←X.base e, X.strict.injective.eq_iff]
    _ = n := by simp [Finset.sum_card_fiberwise_eq_card_filter]

theorem indegree (unique : Function.Injective s) (j : Fin X.m) :
    (Finset.univ.filter (fun i => j∈X.Adj i)).card=(incoming s b (X.height j)).card := by
  classical
  have eq : Finset.univ.filter (fun i => j∈X.Adj i) =
      (incoming s b (X.height j)).image X.src := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, mem_incoming, X.mem_adj]
    constructor
    · rintro ⟨e,he,hd⟩
      exact ⟨e,(X.apex e).symm.trans (congrArg X.height hd),he⟩
    · rintro ⟨e,hd,he⟩
      exact ⟨e,he,X.strict.injective ((X.apex e).trans hd)⟩
  rw [eq]
  apply Finset.card_image_of_injOn
  intro e he f hf hh
  have eb := (X.base e).symm.trans ((congrArg X.height hh).trans (X.base f))
  have ep := mem_incoming.mp he
  have fp := mem_incoming.mp hf
  apply unique
  omega

theorem flow (unique : Function.Injective s) (laws : Conserves L s b) (j : Fin X.m) :
    (Finset.univ.filter (fun i => j∈X.Adj i)).card + (if j.val=0 then 1 else 0) =
      (X.Adj j).card + (if j.val+1=X.m then 1 else 0) := by
  rw [X.indegree unique, X.adj_card unique]
  have h := vertex_balance laws (X.height j)
  simp only [X.last j,X.first j] at h
  split_ifs at * <;> omega

theorem top_empty (hL : 0 < L) (nz : ∀e,s e≠0) (bounds : ∀e,b e+s e ≤ L)
    (laws : Conserves L s b) (i : Fin X.m) (it : i.val+1=X.m) : X.Adj i=∅ := by
  simp [Adj, (X.last i).mpr it, top_no_base hL nz bounds laws]

theorem interior (i : Fin X.m) (p : i.val≠0) (q : i.val+1≠X.m) :
    X.height i∈interiorLevels L s b := by
  have h0 := (X.first i).not.mpr p
  have hL := (X.last i).not.mpr q
  have h := X.occupied_height i
  simp only [occupied,Finset.mem_insert] at h
  exact Finset.mem_filter.mpr ⟨h.resolve_left h0 |>.resolve_left hL,h0,hL⟩

theorem local_degree (hn : 2 ≤ n) (hL : 0 < L) (unique : Function.Injective s)
    (nz : ∀e,s e≠0) (laws : Conserves L s b) (i : Fin X.m) (nt : i.val+1 < X.m) :
    2≤(X.Adj i).card := by
  rw [X.adj_card unique]
  by_cases bot : i.val=0
  · rw [(X.first i).mpr bot]
    exact bottom_two hn hL nz laws
  · have ht := X.interior i bot (by omega)
    rw [←card_neighbors s b unique]
    exact two_neighbors nz laws ht

theorem lower (nz : ∀e,s e≠0) (laws : Conserves L s b) (i : Fin X.m)
    (lo : 0 < i.val) (nt : i.val+1 < X.m) : ∃ j∈X.Adj i, j < i := by
  obtain ⟨e,he,neg⟩ := (interior_steps nz laws (X.interior i (by omega) (by omega))).2
  refine ⟨X.dst e,Finset.mem_image_of_mem _ he, X.strict.lt_iff_lt.mp ?_⟩
  rw [X.apex e,←mem_outgoing.mp he]
  omega

theorem higher (hn : 2 ≤ n) (hL : 0 < L) (nz : ∀e,s e≠0) (bounds : ∀e,0 ≤ b e+s e)
    (laws : Conserves L s b) (i : Fin X.m) (nt : i.val+1 < X.m) :
    ∃ j∈X.Adj i, i < j := by
  by_cases bot : i.val=0
  · have z := (X.first i).mpr bot
    have hbottom := bottom_two hn hL nz laws
    obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0<(outgoing b 0).card by omega)
    have be := mem_outgoing.mp he
    refine ⟨X.dst e,Finset.mem_image_of_mem _ (z ▸ he), X.strict.lt_iff_lt.mp ?_⟩
    rw [z,X.apex e]
    have nn := bounds e
    have ne := nz e
    omega
  · obtain ⟨e,he,pos⟩ := (interior_steps nz laws (X.interior i bot (by omega))).1
    refine ⟨X.dst e, Finset.mem_image_of_mem _ he,X.strict.lt_iff_lt.mp ?_⟩
    rw [X.apex e,←mem_outgoing.mp he]
    omega

theorem harmonic (unique : Function.Injective s) (laws : Conserves L s b)
    (i : Fin X.m) (bot : 0 < i.val) :
    (∑ j∈X.Adj i, (X.height j-X.height i)) = 0 := by
  have inj : Set.InjOn X.dst (↑(outgoing b (X.height i)) : Set (Fin n)) := by
    intro a ha d hd eq
    apply no_parallel unique ha hd
    exact (X.apex a).symm.trans ((congrArg X.height eq).trans (X.apex d))
  have z := vertex_current laws (X.height i)
  rw [if_neg ((X.first i).not.mpr (by omega))] at z
  unfold Adj
  rw [Finset.sum_image inj]
  calc
    _ = ∑ e∈outgoing b (X.height i), s e := Finset.sum_congr rfl (fun e he => by
      rw [X.apex e, mem_outgoing.mp he]; omega)
    _ = 0 := z

end Labels
end TriangleHeight.Encoding

-- SmallNetworks
/-! Complete enumeration of simple ordered height networks for two to eight tiles.
Row i has one bit for each outgoing destination height. The top row is absent. -/

namespace TriangleHeight.Small

abbrev Graph := List Nat

def destinations (m row : Nat) : List Nat :=
  (List.range m).filter (fun j => row.testBit j)

def degree (m row : Nat) : Nat := (destinations m row).length

def total (m : Nat) (g : Graph) : Nat := (g.map (degree m)).sum

/-- No self-loops. Every source has at least two destinations, including a
higher one and, for interior rows, a lower one. -/
def rowOK (m i row : Nat) : Bool :=
  !row.testBit i && decide (2 ≤ degree m row) &&
  (destinations m row).any (fun j => decide (i < j)) &&
  (i == 0 || (destinations m row).any (fun j => decide (j < i)))

def rowsFit (m : Nat) : Nat → Graph → Prop
  | _, [] => True
  | i, b :: g => b < 2^m ∧ rowOK m i b = true ∧ rowsFit m (i+1) g

def balance (m : Nat) (g : Graph) : Bool :=
  (List.range m).all (fun j =>
    let incoming := g.countP (fun row => row.testBit j)
    let outgoing := degree m (g[j]?.getD 0)
    incoming + (if j = 0 then 1 else 0) == outgoing + (if j+1 = m then 1 else 0))

private theorem degree_ge {m i b : Nat} (h : rowOK m i b = true) : 2 ≤ degree m b := by
  simpa [rowOK, Bool.and_eq_true] using (show decide (2 ≤ degree m b) = true from by
    simp only [rowOK, Bool.and_eq_true] at h
    exact h.1.1.2)

private theorem min_total {m i : Nat} {g : Graph} (h : rowsFit m i g) :
    2*g.length ≤ total m g := by
  induction g generalizing i with
  | nil => simp [total]
  | cons b g ih =>
    obtain ⟨_, ok, rem⟩ := h
    have hb := degree_ge ok
    have ht := ih rem
    simp only [List.length_cons]
    change 2 * (g.length+1) ≤ degree m b + total m g
    omega

/-- Generate every row mask in range, with a budget pruning step justified by
the two mandatory outgoing arcs at every remaining row. -/
def generate (m : Nat) : (i rowsLeft budget : Nat) → List Graph
  | _, 0, _ => [[]]
  | i, n+1, budget =>
    ((List.range (2^m)).filter (fun b =>
      rowOK m i b && decide (degree m b + 2*n ≤ budget))).flatMap
      (fun b => (generate m (i+1) n (budget-degree m b)).map (fun g => b :: g))

private theorem exhausts {m i budget : Nat} {g : Graph} (hr : rowsFit m i g)
    (ht : total m g ≤ budget) : g ∈ generate m i g.length budget := by
  induction g generalizing i budget with
  | nil => simp [generate]
  | cons b g ih =>
    obtain ⟨hb, ok, rem⟩ := hr
    have lo := min_total rem
    change degree m b + total m g ≤ budget at ht
    simp only [List.length_cons, generate, List.mem_flatMap, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, List.mem_map]
    refine ⟨b, ⟨hb, ok, by omega⟩, g, ih rem (by omega), rfl⟩

def networks (m : Nat) : List Graph :=
  (generate m 0 (m-1) 8).filter (balance m)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem catalog :
    networks 2 = [] ∧ networks 3 = [] ∧ networks 4 = [[6,5,10]] ∧
    networks 5 = [[6,9,10,20], [10,5,10,20], [12,5,10,18]] := by decide

/-- Arbitrary locally admissible masks satisfying flow balance and the eight-edge
budget occur in the four-element catalog. The vertex bound is derived. -/
theorem classified {m : Nat} {g : Graph} (hm : 2 ≤ m) (len : g.length+1=m)
    (rows : rowsFit m 0 g) (size : total m g ≤ 8) (flow : balance m g = true) :
    (m=4 ∧ g=[6,5,10]) ∨
    (m=5 ∧ (g=[6,9,10,20] ∨ g=[10,5,10,20] ∨ g=[12,5,10,18])) := by
  have bound := min_total rows
  have mem : g ∈ networks m := by
    apply List.mem_filter.mpr
    exact ⟨by simpa [show m-1=g.length by omega] using exhausts rows size, flow⟩
  obtain ⟨n2, n3, n4, n5⟩ := catalog
  have values : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases values with rfl | rfl | rfl | rfl
  · simp [n2] at mem
  · simp [n3] at mem
  · simpa [n4] using mem
  · simpa [n5] using mem

/-- Directed edge differences are injective when no two tiles of equal signed
side length are allowed. -/
def distinctLengths (g : Graph) (u : Nat → ℝ) : Prop :=
  ∀ i j k l, (g[i]?.getD 0).testBit j = true → (g[k]?.getD 0).testBit l = true →
    u j-u i = u l-u k → i=k ∧ j=l

/-- All four candidates admit a pair of equal signed lengths by just one
interior zero-current equation, so none represents a perfect dissection. -/
theorem impossible {m : Nat} {g : Graph} (hm : 2 ≤ m) (len : g.length+1=m)
    (rows : rowsFit m 0 g) (size : total m g ≤ 8) (flow : balance m g = true)
    (u : Nat → ℝ)
    (current : ∀ i, 0 < i → i+1 < m →
      ((destinations m (g[i]?.getD 0)).map (fun j => u j-u i)).sum = 0)
    (unique : distinctLengths g u) : False := by
  have obstruction (p q r : Nat) (hi : 0 < q) (hj : q+1 < m) (neq : p≠q)
      (out : destinations m (g[q]?.getD 0) = [p,r])
      (one : (g[p]?.getD 0).testBit q = true) (two : (g[q]?.getD 0).testBit r = true) :
      False := by
    have eq := current q hi hj
    rw [out] at eq
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at eq
    exact neq (unique p q q r one two (by linarith)).1
  rcases classified hm len rows size flow with ⟨rfl,rfl⟩ | ⟨rfl, g1 | g2 | g3⟩
  · exact obstruction 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · subst g
    exact obstruction 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · subst g
    exact obstruction 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · subst g
    exact obstruction 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end TriangleHeight.Small

-- MaskAdapter
open scoped BigOperators
open TriangleHeight.Small

namespace TriangleHeight.Encoding

private def listMask {m : Nat} : List (Fin m) → Nat
  | [] => 0
  | v :: rest => 2^v.val ||| listMask rest

/-- A set of ordered vertex indices as the bitmask used by the graph catalog. -/
def mask {m : Nat} (A : Finset (Fin m)) : Nat :=
  listMask ((List.finRange m).filter (fun v => decide (v ∈ A)))

private theorem listMask_bit {m : Nat} (vs : List (Fin m)) (j : Nat) :
    (listMask vs).testBit j = true ↔ ∃ v ∈ vs, v.val = j := by
  induction vs with
  | nil => simp [listMask]
  | cons a vs ih =>
    simp only [listMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (eq | ⟨v, hv, eq⟩)
      · exact ⟨a, Or.inl rfl, eq⟩
      · exact ⟨v, Or.inr hv, eq⟩
    · rintro ⟨v, rfl | hv, eq⟩
      · exact Or.inl eq
      · exact Or.inr ⟨v, hv, eq⟩

theorem testBit_mask {m : Nat} (A : Finset (Fin m)) (j : Nat) :
    (mask A).testBit j = true ↔ ∃ v ∈ A, v.val = j := by
  simp only [mask, listMask_bit, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

private theorem listMask_lt {m : Nat} (vs : List (Fin m)) : listMask vs < 2^m := by
  induction vs with
  | nil => exact Nat.two_pow_pos _
  | cons a vs ih =>
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) a.isLt) ih

theorem mask_lt {m : Nat} (A : Finset (Fin m)) : mask A < 2^m :=
  listMask_lt _

theorem mem_destinations_mask {m : Nat} (A : Finset (Fin m)) (j : Nat) :
    j ∈ destinations m (mask A) ↔ ∃ v ∈ A, v.val=j := by
  simp only [destinations, List.mem_filter, List.mem_range, testBit_mask]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨v, _, rfl⟩ := h
    exact v.isLt

private theorem destination_set {m : Nat} (A : Finset (Fin m)) :
    (destinations m (mask A)).toFinset = A.image Fin.val := by
  ext j
  simp only [List.mem_toFinset, mem_destinations_mask, Finset.mem_image]

private theorem destinations_nodup (m row : Nat) : (destinations m row).Nodup :=
  List.nodup_range.filter _

theorem degree_mask {m : Nat} (A : Finset (Fin m)) : degree m (mask A) = A.card := by
  change (destinations m (mask A)).length = A.card
  rw [← List.toFinset_card_of_nodup (destinations_nodup _ _), destination_set,
    Finset.card_image_of_injective _ (fun _ _ h => Fin.ext h)]

theorem sum_destinations_mask {m : Nat} (A : Finset (Fin m)) {R : Type*}
    [AddCommMonoid R] (f : Nat → R) :
    ((destinations m (mask A)).map f).sum = ∑ j ∈ A, f j.val := by
  let B := A.image Fin.val
  have perm : (destinations m (mask A)).Perm B.toList :=
    List.perm_of_nodup_nodup_toFinset_eq (destinations_nodup _ _) (Finset.nodup_toList _)
      (by simpa [B] using destination_set A)
  calc
    _ = (B.toList.map f).sum := (perm.map f).sum_eq
    _ = ∑ j ∈ B, f j := Finset.sum_map_toList B f
    _ = _ := Finset.sum_image (fun _ _ _ _ h => Fin.ext h)

end TriangleHeight.Encoding

-- OrderedRows
open scoped BigOperators
open TriangleHeight.Small

namespace TriangleHeight.Encoding

/-- The sorted vertex indices label the source rows; the top row is suppressed. -/
def packRows {m : ℕ} (A : Fin m → Finset (Fin m)) : Graph :=
  List.ofFn (fun i : Fin (m-1) => mask (A ⟨i.val, by omega⟩))

theorem packRows_length {m : ℕ} (A : Fin m → Finset (Fin m)) :
    (packRows A).length = m-1 := by simp [packRows]

private theorem empty_mask {m : ℕ} : mask (∅ : Finset (Fin m)) = 0 := by
  simp [mask]
  rfl

theorem packRows_get {m : ℕ} (A : Fin m → Finset (Fin m))
    (top : ∀ i : Fin m, i.val+1 = m → A i = ∅) (i : Fin m) :
    (packRows A)[i.val]?.getD 0 = mask (A i) := by
  by_cases h : i.val < m-1
  · simp [packRows, h]
  · have he := top i (by omega)
    simp [packRows, h, he, empty_mask]

theorem packRows_edge {m : ℕ} (A : Fin m → Finset (Fin m))
    (top : ∀ i : Fin m, i.val+1 = m → A i = ∅) (i j : ℕ) :
    ((packRows A)[i]?.getD 0).testBit j = true ↔
      ∃ u v : Fin m, u.val = i ∧ v.val = j ∧ v ∈ A u := by
  by_cases h : i < m
  · let u : Fin m := ⟨i,h⟩
    change ((packRows A)[u.val]?.getD 0).testBit j = true ↔ _
    rw [packRows_get A top u, testBit_mask]
    constructor
    · rintro ⟨v,hv,hj⟩
      exact ⟨u,v,rfl,hj,hv⟩
    · rintro ⟨v,w,hi,hj,hw⟩
      have hvi : v = u := Fin.ext hi
      exact ⟨w,hvi ▸ hw,hj⟩
  · have hi : ¬ i < m-1 := by omega
    have hnone : (packRows A)[i]?.getD 0 = 0 := by simp [packRows, hi]
    rw [hnone]
    constructor
    · simp
    · rintro ⟨u, _, heq, _, _⟩
      exact (h (heq ▸ u.isLt)).elim

private theorem all_rows_fit {m : ℕ} (g : Graph) (start : ℕ)
    (h : ∀ k (hk : k < g.length), g[k] < 2^m ∧ rowOK m (start+k) g[k] = true) :
    rowsFit m start g := by
  induction g generalizing start with
  | nil => trivial
  | cons b g ih =>
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    refine ⟨h0.1,h0.2,ih (start+1) ?_⟩
    intro k hk
    have h1 := h (k+1) (by simpa using hk)
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h1

theorem packRows_fit {m : ℕ} (A : Fin m → Finset (Fin m))
    (noloop : ∀ i, i ∉ A i)
    (low : ∀ i : Fin m, i.val+1 < m → 2 ≤ (A i).card)
    (higher : ∀ i : Fin m, i.val+1 < m → ∃ j ∈ A i, i < j)
    (lower : ∀ i : Fin m, i.val+1 < m → 0 < i.val → ∃ j ∈ A i, j < i) :
    rowsFit m 0 (packRows A) := by
  apply all_rows_fit
  intro k hk
  rw [packRows_length] at hk
  let i : Fin m := ⟨k,by omega⟩
  have hi : i.val+1 < m := by change k+1 < m; omega
  have hmask : (packRows A)[k]'(by rw [packRows_length]; exact hk) = mask (A i) := by
    simp [packRows,i,List.getElem_ofFn]
  rw [hmask, Nat.zero_add]
  refine ⟨mask_lt _, ?_⟩
  have none : (mask (A i)).testBit k = false := by
    by_contra! h
    obtain ⟨v,hv,eq⟩ := (testBit_mask _ _).mp (by simpa using h)
    have heq : v=i := Fin.ext eq
    exact noloop i (heq ▸ hv)
  obtain ⟨v,hv,hgt⟩ := higher i hi
  have up : (destinations m (mask (A i))).any (fun j => decide (k < j)) = true :=
    List.any_eq_true.mpr ⟨v.val,(mem_destinations_mask _ _).mpr ⟨v,hv,rfl⟩,
      decide_eq_true (show k < v.val from hgt)⟩
  have down : (k == 0 || (destinations m (mask (A i))).any (fun j => decide (j < k))) = true := by
    by_cases h0 : k=0
    · simp [h0]
    · obtain ⟨w,hw,hlt⟩ := lower i hi (by change 0 < k; omega)
      have hit : (destinations m (mask (A i))).any (fun j => decide (j < k)) = true :=
        List.any_eq_true.mpr ⟨w.val,(mem_destinations_mask _ _).mpr ⟨w,hw,rfl⟩,
          decide_eq_true (show w.val < k from hlt)⟩
      simp [hit]
  simp only [rowOK, none, Bool.not_false, degree_mask, decide_eq_true (low i hi), up, down]
  decide

private theorem append_top {m : ℕ} (A : Fin (m+1) → Finset (Fin (m+1)))
    (top : ∀ i : Fin (m+1), i.val+1 = m+1 → A i = ∅) :
    List.ofFn (fun i => mask (A i)) = packRows A ++ [0] := by
  rw [List.ofFn_succ', top (Fin.last m) (by simp), empty_mask]
  simp [List.concat_eq_append, packRows]
  funext i
  exact congrArg (fun j => mask (A j)) (Fin.ext rfl)

theorem packRows_total {m : ℕ} (A : Fin m → Finset (Fin m))
    (top : ∀ i : Fin m, i.val+1=m → A i=∅) :
    total m (packRows A) = ∑ i, (A i).card := by
  cases m with
  | zero => simp [packRows,total]
  | succ k =>
    have he := congrArg (fun (g : Graph) => (g.map (degree (k+1))).sum) (append_top A top)
    have hz : degree (k+1) 0 = 0 := by simp [degree, destinations]
    simpa only [total, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, hz, Nat.add_zero, List.map_ofFn, List.sum_ofFn,
      Function.comp_apply, degree_mask] using he.symm

private theorem list_count_sum {α : Type*} (xs : List α) (p : α → Bool) :
    xs.countP p = (xs.map (fun a => if p a then 1 else 0)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases hp : p x <;> simp [hp, ih, Nat.add_comm]

theorem packRows_incoming {m : ℕ} (A : Fin m → Finset (Fin m))
    (top : ∀ i : Fin m, i.val+1=m → A i=∅) (j : Fin m) :
    (packRows A).countP (fun r => r.testBit j.val) =
      (Finset.univ.filter (fun i => j ∈ A i)).card := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ k =>
    have he := congrArg (fun (g : Graph) => g.countP (fun r => r.testBit j.val)) (append_top A top)
    rw [list_count_sum (List.ofFn _), List.map_ofFn, List.sum_ofFn] at he
    have hbit (i : Fin (k+1)) : (mask (A i)).testBit j.val = true ↔ j ∈ A i := by
      rw [testBit_mask]
      exact ⟨fun ⟨v,hv,heq⟩ => (Fin.ext heq : v=j) ▸ hv, fun hj => ⟨j,hj,rfl⟩⟩
    simp [hbit, Finset.sum_boole] at he
    exact he.symm

theorem packRows_balance {m : ℕ} (A : Fin m → Finset (Fin m))
    (top : ∀ i : Fin m, i.val+1=m → A i=∅)
    (h : ∀ j : Fin m, (Finset.univ.filter (fun i => j ∈ A i)).card +
      (if j.val=0 then 1 else 0) = (A j).card + (if j.val+1=m then 1 else 0)) :
    balance m (packRows A) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  let q : Fin m := ⟨j,List.mem_range.mp hj⟩
  apply beq_iff_eq.mpr
  change (packRows A).countP (fun r => r.testBit q.val) + _ =
    degree m ((packRows A)[q.val]?.getD 0) + _
  rw [packRows_incoming A top q, packRows_get A top q, degree_mask]
  exact h q

end TriangleHeight.Encoding

-- OrderedAxis
namespace TriangleHeight.Encoding

open TriangleHeight.Small

/-- A bridge to the enumerated ordered-mask graph with source identities preserved. -/
structure Packed (n : ℕ) (L : ℤ) (s b : Fin n → ℤ) where
  m : ℕ
  g : Graph
  u : ℕ → ℝ
  src : Fin n → ℕ
  dst : Fin n → ℕ
  enough : 2 ≤ m
  len : g.length+1=m
  fit : rowsFit m 0 g
  size : total m g=n
  balanced : balance m g=true
  current : ∀ i, 0 < i → i+1 < m →
    ((destinations m (g[i]?.getD 0)).map (fun j => u j-u i)).sum=0
  unique : distinctLengths g u
  zero : u 0=0
  top : u (m-1)=(L:ℝ)
  base (e) : u (src e)=(b e : ℝ)
  side (e) : u (dst e)-u (src e)=(s e : ℝ)
  edge_iff (i j : ℕ) : (g[i]?.getD 0).testBit j=true ↔ ∃e,src e=i ∧ dst e=j

namespace Labels

def realHeight {n L s b} (X : Labels n L s b) (i : ℕ) : ℝ :=
  if h : i < X.m then ((X.height ⟨i,h⟩ : ℤ):ℝ) else 0

@[simp] theorem realHeight_val {n L s b} (X : Labels n L s b) (i : Fin X.m) :
    X.realHeight i.val=(X.height i : ℝ) := by simp [realHeight,i.isLt]

end Labels

theorem pack_profile {n : ℕ} {L : ℤ} {s b : Fin n → ℤ} (hn : 2 ≤ n) (hL : 0 < L)
    (distinct : Function.Injective s) (nz : ∀e,s e≠0)
    (bounds : ∀e,0 ≤ b e ∧ b e ≤ L ∧ 0 ≤ b e+s e ∧ b e+s e ≤ L)
    (laws : Conserves L s b) : Nonempty (Packed n L s b) := by
  classical
  obtain ⟨X⟩ := labels_exist hL bounds
  let g := packRows X.Adj
  have empty := X.top_empty hL nz (fun e => (bounds e).2.2.2) laws
  have edge (i j : ℕ) : (g[i]?.getD 0).testBit j=true ↔
      ∃e, (X.src e).val=i ∧ (X.dst e).val=j := by
    rw [show (g[i]?.getD 0).testBit j=true ↔ _ from packRows_edge X.Adj empty i j]
    constructor
    · rintro ⟨v,w,vv,ww,hw⟩
      obtain ⟨e,he,hd⟩ := X.mem_adj.mp hw
      exact ⟨e, (congrArg Fin.val he).trans vv, (congrArg Fin.val hd).trans ww⟩
    · rintro ⟨e,he,hd⟩
      exact ⟨X.src e,X.dst e,he,hd,X.mem_adj.mpr ⟨e,rfl,rfl⟩⟩
  have source (e : Fin n) : X.realHeight (X.src e).val=(b e : ℝ) := by
    rw [X.realHeight_val, X.base]
  have length (e : Fin n) : X.realHeight (X.dst e).val-X.realHeight (X.src e).val=(s e:ℝ) := by
    rw [X.realHeight_val, X.realHeight_val, X.base, X.apex, Int.cast_add]
    ring
  have hm := X.enough
  refine ⟨{
    m := X.m, g := g, u := X.realHeight, src := fun e => (X.src e).val, dst := fun e => (X.dst e).val,
    enough := hm, len := ?_, fit := ?_, size := ?_, balanced := ?_, current := ?_,
    unique := ?_, zero := ?_, top := ?_, base := source, side := length, edge_iff := edge }⟩
  · change (packRows X.Adj).length+1=X.m
    rw [packRows_length]
    omega
  · exact packRows_fit X.Adj (X.no_loop nz) (X.local_degree hn hL distinct nz laws)
      (X.higher hn hL nz (fun e => (bounds e).2.2.1) laws) (fun i nt lo => X.lower nz laws i lo nt)
  · exact (packRows_total X.Adj empty).trans (X.total_degree distinct)
  · exact packRows_balance X.Adj empty (X.flow distinct laws)
  · intro i lo hi
    let v : Fin X.m := ⟨i,by omega⟩
    change ((destinations X.m ((packRows X.Adj)[v.val]?.getD 0)).map
      (fun j => X.realHeight j-X.realHeight v.val)).sum=0
    rw [packRows_get X.Adj empty v, sum_destinations_mask]
    simp only [X.realHeight_val]
    exact_mod_cast X.harmonic distinct laws v lo
  · intro i j k l e1 e2 same
    obtain ⟨a,rfl,rfl⟩ := (edge i j).mp e1
    obtain ⟨d,rfl,rfl⟩ := (edge k l).mp e2
    rw [length, length] at same
    have eq : a=d := distinct (by exact_mod_cast same)
    subst d
    exact ⟨rfl,rfl⟩
  · let v : Fin X.m := ⟨0,by omega⟩
    change X.realHeight v.val=0
    rw [X.realHeight_val, (X.first v).mpr rfl, Int.cast_zero]
  · let v : Fin X.m := ⟨X.m-1, by omega⟩
    change X.realHeight v.val=(L:ℝ)
    rw [X.realHeight_val, (X.last v).mpr (show X.m-1+1=X.m by omega)]

end TriangleHeight.Encoding

-- NineNetworks
/-! Extension of complete simple directed height-network exclusion to nine edges. -/

namespace TriangleHeight.Small.Nine

open TriangleHeight.Small

/-- The aggregate degree bound and the pruning completeness hold for every budget. -/
private theorem row_bound {m i : Nat} {g : Graph} (h : rowsFit m i g) :
    2*g.length ≤ total m g := by
  induction g generalizing i with
  | nil => simp [total]
  | cons b g ih =>
    obtain ⟨_, ok, rem⟩ := h
    simp only [rowOK, Bool.and_eq_true] at ok
    have one : 2 ≤ degree m b := of_decide_eq_true ok.1.1.2
    have rest := ih rem
    change 2 * (g.length+1) ≤ degree m b + total m g
    omega

private theorem generate_complete {m i budget : Nat} {g : Graph} (hr : rowsFit m i g)
    (ht : total m g ≤ budget) : g ∈ generate m i g.length budget := by
  induction g generalizing i budget with
  | nil => simp [generate]
  | cons b g ih =>
    obtain ⟨hb, ok, rem⟩ := hr
    have lo := row_bound rem
    change degree m b + total m g ≤ budget at ht
    simp only [List.length_cons, generate, List.mem_flatMap, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, List.mem_map]
    exact ⟨b, ⟨hb, ok, by omega⟩, g, ih rem (by omega), rfl⟩

def networks (m : Nat) : List Graph :=
  (generate m 0 (m-1) 9).filter (fun g => balance m g && decide (total m g = 9))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem catalog :
    networks 2 = [] ∧ networks 3 = [] ∧ networks 4 = [] ∧
    networks 5 = [[6,13,10,18], [12,9,10,22], [14,5,9,18], [14,5,10,17]] := by decide

theorem classified {m : Nat} {g : Graph} (hm : 2 ≤ m) (len : g.length+1=m)
    (rows : rowsFit m 0 g) (size : total m g = 9) (flow : balance m g = true) :
    m=5 ∧ (g=[6,13,10,18] ∨ g=[12,9,10,22] ∨ g=[14,5,9,18] ∨ g=[14,5,10,17]) := by
  have lo := row_bound rows
  have mem : g ∈ networks m := by
    apply List.mem_filter.mpr
    exact ⟨by simpa [show m-1=g.length by omega] using generate_complete rows size.le,
           by simp [flow, size]⟩
  obtain ⟨n2, n3, n4, n5⟩ := catalog
  have values : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases values with rfl | rfl | rfl | rfl
  · simp [n2] at mem
  · simp [n3] at mem
  · simp [n4] at mem
  · simpa [n5] using mem

/-- Every nine-edge possibility has two equal directed lengths. The reversed
case detects two downward edges bracketing an interior harmonic vertex. -/
theorem impossible {m : Nat} {g : Graph} (hm : 2 ≤ m) (len : g.length+1=m)
    (rows : rowsFit m 0 g) (size : total m g = 9) (flow : balance m g = true)
    (u : Nat → ℝ)
    (current : ∀ i, 0 < i → i+1 < m →
      ((destinations m (g[i]?.getD 0)).map (fun j => u j-u i)).sum = 0)
    (unique : distinctLengths g u) : False := by
  let edge := fun i j : Nat => (g[i]?.getD 0).testBit j = true
  have obstruction (p q r : Nat) (hi : 0 < q) (hj : q+1 < m) (neq : p≠q) (rev : q≠r)
      (out : destinations m (g[q]?.getD 0) = [p,r])
      (chain : edge p q ∧ edge q r ∨ edge q p ∧ edge r q) : False := by
    have eq := current q hi hj
    rw [out] at eq
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at eq
    rcases chain with ⟨pq, qr⟩ | ⟨qp, rq⟩
    · exact neq (unique p q q r pq qr (by linarith)).1
    · exact rev (unique q p r q qp rq (by linarith)).1
  obtain ⟨rfl, a | b | c | d⟩ := classified hm len rows size flow
  · subst g
    exact obstruction 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl ⟨by decide, by decide⟩)
  · subst g
    exact obstruction 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inr ⟨by decide, by decide⟩)
  · subst g
    exact obstruction 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl ⟨by decide, by decide⟩)
  · subst g
    exact obstruction 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl ⟨by decide, by decide⟩)

/-- The eight-edge theorem and the new exact-nine theorem cover the full budget. -/
theorem impossibleThroughNine {m : Nat} {g : Graph} (hm : 2 ≤ m) (len : g.length+1=m)
    (rows : rowsFit m 0 g) (size : total m g ≤ 9) (flow : balance m g = true)
    (u : Nat → ℝ)
    (current : ∀ i, 0 < i → i+1 < m →
      ((destinations m (g[i]?.getD 0)).map (fun j => u j-u i)).sum = 0)
    (unique : distinctLengths g u) : False := by
  by_cases small : total m g ≤ 8
  · exact TriangleHeight.Small.impossible hm len rows small flow u current unique
  · exact impossible hm len rows (by omega) flow u current unique

end TriangleHeight.Small.Nine

-- OrderedSmall
namespace TriangleHeight.Encoding

/-- The original one-axis integer profile hypotheses from R2 already contradict
each other for orders two through nine. No geometric encoding is assumed here. -/
theorem no_profile_through_nine {n : ℕ} {L : ℤ} {s b : Fin n → ℤ}
    (hn : 2 ≤ n) (size : n≤9) (hL : 0 < L) (distinct : Function.Injective s)
    (nz : ∀e,s e≠0) (bounds : ∀e,0 ≤ b e ∧ b e ≤ L ∧ 0 ≤ b e+s e ∧ b e+s e ≤ L)
    (laws : Conserves L s b) : False := by
  obtain ⟨P⟩ := pack_profile hn hL distinct nz bounds laws
  exact TriangleHeight.Small.Nine.impossibleThroughNine P.enough P.len P.fit
    (P.size.le.trans size) P.balanced P.u P.current P.unique

end TriangleHeight.Encoding

-- TenCatalog
namespace TriangleHeight.Small.Ten
open TriangleHeight.Small


theorem min_edges {m i : Nat} {g : Graph} (h : rowsFit m i g) :
    2*g.length ≤ total m g := by
  induction g generalizing i with
  | nil => simp [total]
  | cons b g ih =>
    obtain ⟨_, ok, rem⟩ := h
    simp only [rowOK, Bool.and_eq_true] at ok
    have one : 2 ≤ degree m b := of_decide_eq_true ok.1.1.2
    have rest := ih rem
    change 2 * (g.length+1) ≤ degree m b + total m g
    omega

theorem generate_complete {m i budget : Nat} {g : Graph} (hr : rowsFit m i g)
    (ht : total m g ≤ budget) : g ∈ generate m i g.length budget := by
  induction g generalizing i budget with
  | nil => simp [generate]
  | cons b g ih =>
    obtain ⟨hb, ok, rem⟩ := hr
    have lo := min_edges rem
    change degree m b + total m g ≤ budget at ht
    simp only [List.length_cons, generate, List.mem_flatMap, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, List.mem_map]
    exact ⟨b, ⟨hb, ok, by omega⟩, g, ih rem (by omega), rfl⟩

def networks (m : Nat) : List Graph :=
  (generate m 0 (m-1) 10).filter (fun g => balance m g && decide (total m g = 10))

theorem appears {m : Nat} {g : Graph} (len : g.length+1=m)
    (rows : rowsFit m 0 g) (size : total m g = 10) (flow : balance m g = true) :
    g ∈ networks m := by
  apply List.mem_filter.mpr
  exact ⟨by simpa [show m-1=g.length by omega] using generate_complete rows size.le,
         by simp [flow, size]⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem catalog_2 : networks 2 = [] := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem catalog_3 : networks 3 = [] := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem catalog_4 : networks 4 = [] := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem catalog_5 : networks 5 = [[10,13,10,22],[14,5,11,20],[14,9,9,22],[14,9,10,21]] := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem catalog_6 : networks 6 = [[6,9,18,20,40],[6,17,10,20,40],[10,5,18,20,40],[10,9,18,20,36],[10,17,10,20,36],[12,5,18,18,40],[12,9,18,18,36],[12,9,18,20,34],[12,17,10,18,36],[12,17,10,20,34],[18,5,10,20,40],[18,9,10,20,36],[20,5,10,18,40],[20,9,10,18,36],[20,9,10,20,34],[24,5,10,18,36],[24,5,10,20,34]] := by decide

end TriangleHeight.Small.Ten

-- TenCases
namespace TriangleHeight.Small.Ten
open TriangleHeight.Small

abbrev current (m : Nat) (g : Graph) (u : Nat → ℝ) := ∀ i, 0 < i → i+1 < m →
  ((destinations m (g[i]?.getD 0)).map (fun j => u j-u i)).sum = 0

def edge (g : Graph) (i j : Nat) := (g[i]?.getD 0).testBit j = true

theorem case_1 (u : Nat → ℝ) (cur : current 5 [10,13,10,22] u)
    (unq : distinctLengths [10,13,10,22] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 2 - u 1) + (u 3 - u 1) = 0 := by
    rw [show destinations 5 (([10,13,10,22] : Graph)[1]?.getD 0) = [0,2,3] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 3 - u 2) = 0 := by
    rw [show destinations 5 (([10,13,10,22] : Graph)[2]?.getD 0) = [1,3] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 1 - u 3) + (u 2 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 5 (([10,13,10,22] : Graph)[3]?.getD 0) = [1,2,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  exact (by decide : (0:Nat) ≠ 3) (unq 0 1 3 4 (by decide) (by decide) (by linarith only [e1, e2, e3])).1

theorem case_2 (u : Nat → ℝ) (cur : current 5 [14,5,11,20] u)
    (unq : distinctLengths [14,5,11,20] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 2 - u 1) = 0 := by
    rw [show destinations 5 (([14,5,11,20] : Graph)[1]?.getD 0) = [0,2] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 0 - u 2) + (u 1 - u 2) + (u 3 - u 2) = 0 := by
    rw [show destinations 5 (([14,5,11,20] : Graph)[2]?.getD 0) = [0,1,3] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 2 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 5 (([14,5,11,20] : Graph)[3]?.getD 0) = [2,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  exact (by decide : (0:Nat) ≠ 1) (unq 0 1 1 2 (by decide) (by decide) (by linarith only [e1, e2, e3])).1

theorem case_3 (u : Nat → ℝ) (cur : current 5 [14,9,9,22] u)
    (unq : distinctLengths [14,9,9,22] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 3 - u 1) = 0 := by
    rw [show destinations 5 (([14,9,9,22] : Graph)[1]?.getD 0) = [0,3] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 0 - u 2) + (u 3 - u 2) = 0 := by
    rw [show destinations 5 (([14,9,9,22] : Graph)[2]?.getD 0) = [0,3] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 1 - u 3) + (u 2 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 5 (([14,9,9,22] : Graph)[3]?.getD 0) = [1,2,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  exact (by decide : (1:Nat) ≠ 2) (unq 0 1 0 2 (by decide) (by decide) (by linarith only [e1, e2, e3])).2

theorem case_4 (u : Nat → ℝ) (cur : current 5 [14,9,10,21] u)
    (unq : distinctLengths [14,9,10,21] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 3 - u 1) = 0 := by
    rw [show destinations 5 (([14,9,10,21] : Graph)[1]?.getD 0) = [0,3] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 3 - u 2) = 0 := by
    rw [show destinations 5 (([14,9,10,21] : Graph)[2]?.getD 0) = [1,3] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 0 - u 3) + (u 2 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 5 (([14,9,10,21] : Graph)[3]?.getD 0) = [0,2,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  exact (by decide : (0:Nat) ≠ 1) (unq 0 1 1 3 (by decide) (by decide) (by linarith only [e1, e2, e3])).1

theorem case_5 (u : Nat → ℝ) (cur : current 6 [6,9,18,20,40] u)
    (unq : distinctLengths [6,9,18,20,40] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 3 - u 1) = 0 := by
    rw [show destinations 6 (([6,9,18,20,40] : Graph)[1]?.getD 0) = [0,3] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 4 - u 2) = 0 := by
    rw [show destinations 6 (([6,9,18,20,40] : Graph)[2]?.getD 0) = [1,4] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 2 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 6 (([6,9,18,20,40] : Graph)[3]?.getD 0) = [2,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  have h4 := cur 4 (by decide) (by decide)
  have e4 : (u 3 - u 4) + (u 5 - u 4) = 0 := by
    rw [show destinations 6 (([6,9,18,20,40] : Graph)[4]?.getD 0) = [3,5] by decide] at h4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
    linarith only [h4]
  exact (by decide : (0:Nat) ≠ 1) (unq 0 1 1 3 (by decide) (by decide) (by linarith only [e1, e2, e3, e4])).1

theorem case_6 (u : Nat → ℝ) (cur : current 6 [6,17,10,20,40] u)
    (unq : distinctLengths [6,17,10,20,40] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 4 - u 1) = 0 := by
    rw [show destinations 6 (([6,17,10,20,40] : Graph)[1]?.getD 0) = [0,4] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 3 - u 2) = 0 := by
    rw [show destinations 6 (([6,17,10,20,40] : Graph)[2]?.getD 0) = [1,3] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 2 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 6 (([6,17,10,20,40] : Graph)[3]?.getD 0) = [2,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  have h4 := cur 4 (by decide) (by decide)
  have e4 : (u 3 - u 4) + (u 5 - u 4) = 0 := by
    rw [show destinations 6 (([6,17,10,20,40] : Graph)[4]?.getD 0) = [3,5] by decide] at h4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
    linarith only [h4]
  exact (by decide : (0:Nat) ≠ 1) (unq 0 1 1 4 (by decide) (by decide) (by linarith only [e1, e2, e3, e4])).1

theorem case_7 (u : Nat → ℝ) (cur : current 6 [10,5,18,20,40] u)
    (unq : distinctLengths [10,5,18,20,40] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 2 - u 1) = 0 := by
    rw [show destinations 6 (([10,5,18,20,40] : Graph)[1]?.getD 0) = [0,2] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 4 - u 2) = 0 := by
    rw [show destinations 6 (([10,5,18,20,40] : Graph)[2]?.getD 0) = [1,4] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 2 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 6 (([10,5,18,20,40] : Graph)[3]?.getD 0) = [2,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  have h4 := cur 4 (by decide) (by decide)
  have e4 : (u 3 - u 4) + (u 5 - u 4) = 0 := by
    rw [show destinations 6 (([10,5,18,20,40] : Graph)[4]?.getD 0) = [3,5] by decide] at h4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
    linarith only [h4]
  exact (by decide : (0:Nat) ≠ 1) (unq 0 1 1 2 (by decide) (by decide) (by linarith only [e1, e2, e3, e4])).1

theorem case_8 (u : Nat → ℝ) (cur : current 6 [10,9,18,20,36] u)
    (unq : distinctLengths [10,9,18,20,36] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 3 - u 1) = 0 := by
    rw [show destinations 6 (([10,9,18,20,36] : Graph)[1]?.getD 0) = [0,3] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 4 - u 2) = 0 := by
    rw [show destinations 6 (([10,9,18,20,36] : Graph)[2]?.getD 0) = [1,4] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 2 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 6 (([10,9,18,20,36] : Graph)[3]?.getD 0) = [2,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  have h4 := cur 4 (by decide) (by decide)
  have e4 : (u 2 - u 4) + (u 5 - u 4) = 0 := by
    rw [show destinations 6 (([10,9,18,20,36] : Graph)[4]?.getD 0) = [2,5] by decide] at h4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
    linarith only [h4]
  exact (by decide : (0:Nat) ≠ 1) (unq 0 1 1 3 (by decide) (by decide) (by linarith only [e1, e2, e3, e4])).1

theorem case_9 (u : Nat → ℝ) (cur : current 6 [10,17,10,20,36] u)
    (unq : distinctLengths [10,17,10,20,36] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 4 - u 1) = 0 := by
    rw [show destinations 6 (([10,17,10,20,36] : Graph)[1]?.getD 0) = [0,4] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 3 - u 2) = 0 := by
    rw [show destinations 6 (([10,17,10,20,36] : Graph)[2]?.getD 0) = [1,3] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 2 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 6 (([10,17,10,20,36] : Graph)[3]?.getD 0) = [2,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  have h4 := cur 4 (by decide) (by decide)
  have e4 : (u 2 - u 4) + (u 5 - u 4) = 0 := by
    rw [show destinations 6 (([10,17,10,20,36] : Graph)[4]?.getD 0) = [2,5] by decide] at h4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
    linarith only [h4]
  exact (by decide : (0:Nat) ≠ 1) (unq 0 1 1 4 (by decide) (by decide) (by linarith only [e1, e2, e3, e4])).1

theorem case_10 (u : Nat → ℝ) (cur : current 6 [12,5,18,18,40] u)
    (unq : distinctLengths [12,5,18,18,40] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 2 - u 1) = 0 := by
    rw [show destinations 6 (([12,5,18,18,40] : Graph)[1]?.getD 0) = [0,2] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 4 - u 2) = 0 := by
    rw [show destinations 6 (([12,5,18,18,40] : Graph)[2]?.getD 0) = [1,4] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 1 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 6 (([12,5,18,18,40] : Graph)[3]?.getD 0) = [1,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  have h4 := cur 4 (by decide) (by decide)
  have e4 : (u 3 - u 4) + (u 5 - u 4) = 0 := by
    rw [show destinations 6 (([12,5,18,18,40] : Graph)[4]?.getD 0) = [3,5] by decide] at h4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
    linarith only [h4]
  exact (by decide : (2:Nat) ≠ 3) (unq 0 2 0 3 (by decide) (by decide) (by linarith only [e1, e2, e3, e4])).2

theorem case_11 (u : Nat → ℝ) (cur : current 6 [12,9,18,18,36] u)
    (unq : distinctLengths [12,9,18,18,36] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 3 - u 1) = 0 := by
    rw [show destinations 6 (([12,9,18,18,36] : Graph)[1]?.getD 0) = [0,3] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 4 - u 2) = 0 := by
    rw [show destinations 6 (([12,9,18,18,36] : Graph)[2]?.getD 0) = [1,4] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 1 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 6 (([12,9,18,18,36] : Graph)[3]?.getD 0) = [1,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  have h4 := cur 4 (by decide) (by decide)
  have e4 : (u 2 - u 4) + (u 5 - u 4) = 0 := by
    rw [show destinations 6 (([12,9,18,18,36] : Graph)[4]?.getD 0) = [2,5] by decide] at h4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
    linarith only [h4]
  exact (by decide : (2:Nat) ≠ 3) (unq 0 2 0 3 (by decide) (by decide) (by linarith only [e1, e2, e3, e4])).2

theorem case_12 (u : Nat → ℝ) (cur : current 6 [12,9,18,20,34] u)
    : 11 * (u 1 - u 0) = 3 * (u 5 - u 0) ∧ 11 * (u 2 - u 0) = 5 * (u 5 - u 0) ∧ 11 * (u 3 - u 0) = 6 * (u 5 - u 0) ∧ 11 * (u 4 - u 0) = 7 * (u 5 - u 0) := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 3 - u 1) = 0 := by
    rw [show destinations 6 (([12,9,18,20,34] : Graph)[1]?.getD 0) = [0,3] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 4 - u 2) = 0 := by
    rw [show destinations 6 (([12,9,18,20,34] : Graph)[2]?.getD 0) = [1,4] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 2 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 6 (([12,9,18,20,34] : Graph)[3]?.getD 0) = [2,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  have h4 := cur 4 (by decide) (by decide)
  have e4 : (u 1 - u 4) + (u 5 - u 4) = 0 := by
    rw [show destinations 6 (([12,9,18,20,34] : Graph)[4]?.getD 0) = [1,5] by decide] at h4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
    linarith only [h4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [e1, e2, e3, e4]

theorem case_13 (u : Nat → ℝ) (cur : current 6 [12,17,10,18,36] u)
    : 11 * (u 1 - u 0) = 4 * (u 5 - u 0) ∧ 11 * (u 2 - u 0) = 5 * (u 5 - u 0) ∧ 11 * (u 3 - u 0) = 6 * (u 5 - u 0) ∧ 11 * (u 4 - u 0) = 8 * (u 5 - u 0) := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 4 - u 1) = 0 := by
    rw [show destinations 6 (([12,17,10,18,36] : Graph)[1]?.getD 0) = [0,4] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 3 - u 2) = 0 := by
    rw [show destinations 6 (([12,17,10,18,36] : Graph)[2]?.getD 0) = [1,3] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 1 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 6 (([12,17,10,18,36] : Graph)[3]?.getD 0) = [1,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  have h4 := cur 4 (by decide) (by decide)
  have e4 : (u 2 - u 4) + (u 5 - u 4) = 0 := by
    rw [show destinations 6 (([12,17,10,18,36] : Graph)[4]?.getD 0) = [2,5] by decide] at h4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
    linarith only [h4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [e1, e2, e3, e4]

theorem case_14 (u : Nat → ℝ) (cur : current 6 [12,17,10,20,34] u)
    (unq : distinctLengths [12,17,10,20,34] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 4 - u 1) = 0 := by
    rw [show destinations 6 (([12,17,10,20,34] : Graph)[1]?.getD 0) = [0,4] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 3 - u 2) = 0 := by
    rw [show destinations 6 (([12,17,10,20,34] : Graph)[2]?.getD 0) = [1,3] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 2 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 6 (([12,17,10,20,34] : Graph)[3]?.getD 0) = [2,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  have h4 := cur 4 (by decide) (by decide)
  have e4 : (u 1 - u 4) + (u 5 - u 4) = 0 := by
    rw [show destinations 6 (([12,17,10,20,34] : Graph)[4]?.getD 0) = [1,5] by decide] at h4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
    linarith only [h4]
  exact (by decide : (1:Nat) ≠ 4) (unq 1 0 4 1 (by decide) (by decide) (by linarith only [e1, e2, e3, e4])).1

theorem case_15 (u : Nat → ℝ) (cur : current 6 [18,5,10,20,40] u)
    (unq : distinctLengths [18,5,10,20,40] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 2 - u 1) = 0 := by
    rw [show destinations 6 (([18,5,10,20,40] : Graph)[1]?.getD 0) = [0,2] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 3 - u 2) = 0 := by
    rw [show destinations 6 (([18,5,10,20,40] : Graph)[2]?.getD 0) = [1,3] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 2 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 6 (([18,5,10,20,40] : Graph)[3]?.getD 0) = [2,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  have h4 := cur 4 (by decide) (by decide)
  have e4 : (u 3 - u 4) + (u 5 - u 4) = 0 := by
    rw [show destinations 6 (([18,5,10,20,40] : Graph)[4]?.getD 0) = [3,5] by decide] at h4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
    linarith only [h4]
  exact (by decide : (0:Nat) ≠ 1) (unq 0 1 1 2 (by decide) (by decide) (by linarith only [e1, e2, e3, e4])).1

theorem case_16 (u : Nat → ℝ) (cur : current 6 [18,9,10,20,36] u)
    (unq : distinctLengths [18,9,10,20,36] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 3 - u 1) = 0 := by
    rw [show destinations 6 (([18,9,10,20,36] : Graph)[1]?.getD 0) = [0,3] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 3 - u 2) = 0 := by
    rw [show destinations 6 (([18,9,10,20,36] : Graph)[2]?.getD 0) = [1,3] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 2 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 6 (([18,9,10,20,36] : Graph)[3]?.getD 0) = [2,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  have h4 := cur 4 (by decide) (by decide)
  have e4 : (u 2 - u 4) + (u 5 - u 4) = 0 := by
    rw [show destinations 6 (([18,9,10,20,36] : Graph)[4]?.getD 0) = [2,5] by decide] at h4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
    linarith only [h4]
  exact (by decide : (0:Nat) ≠ 1) (unq 0 1 1 3 (by decide) (by decide) (by linarith only [e1, e2, e3, e4])).1

theorem case_17 (u : Nat → ℝ) (cur : current 6 [20,5,10,18,40] u)
    (unq : distinctLengths [20,5,10,18,40] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 2 - u 1) = 0 := by
    rw [show destinations 6 (([20,5,10,18,40] : Graph)[1]?.getD 0) = [0,2] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 3 - u 2) = 0 := by
    rw [show destinations 6 (([20,5,10,18,40] : Graph)[2]?.getD 0) = [1,3] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 1 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 6 (([20,5,10,18,40] : Graph)[3]?.getD 0) = [1,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  have h4 := cur 4 (by decide) (by decide)
  have e4 : (u 3 - u 4) + (u 5 - u 4) = 0 := by
    rw [show destinations 6 (([20,5,10,18,40] : Graph)[4]?.getD 0) = [3,5] by decide] at h4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
    linarith only [h4]
  exact (by decide : (0:Nat) ≠ 3) (unq 0 2 3 4 (by decide) (by decide) (by linarith only [e1, e2, e3, e4])).1

theorem case_18 (u : Nat → ℝ) (cur : current 6 [20,9,10,18,36] u)
    (unq : distinctLengths [20,9,10,18,36] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 3 - u 1) = 0 := by
    rw [show destinations 6 (([20,9,10,18,36] : Graph)[1]?.getD 0) = [0,3] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 3 - u 2) = 0 := by
    rw [show destinations 6 (([20,9,10,18,36] : Graph)[2]?.getD 0) = [1,3] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 1 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 6 (([20,9,10,18,36] : Graph)[3]?.getD 0) = [1,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  have h4 := cur 4 (by decide) (by decide)
  have e4 : (u 2 - u 4) + (u 5 - u 4) = 0 := by
    rw [show destinations 6 (([20,9,10,18,36] : Graph)[4]?.getD 0) = [2,5] by decide] at h4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
    linarith only [h4]
  exact (by decide : (0:Nat) ≠ 4) (unq 0 2 4 5 (by decide) (by decide) (by linarith only [e1, e2, e3, e4])).1

theorem case_19 (u : Nat → ℝ) (cur : current 6 [20,9,10,20,34] u)
    (unq : distinctLengths [20,9,10,20,34] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 3 - u 1) = 0 := by
    rw [show destinations 6 (([20,9,10,20,34] : Graph)[1]?.getD 0) = [0,3] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 3 - u 2) = 0 := by
    rw [show destinations 6 (([20,9,10,20,34] : Graph)[2]?.getD 0) = [1,3] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 2 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 6 (([20,9,10,20,34] : Graph)[3]?.getD 0) = [2,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  have h4 := cur 4 (by decide) (by decide)
  have e4 : (u 1 - u 4) + (u 5 - u 4) = 0 := by
    rw [show destinations 6 (([20,9,10,20,34] : Graph)[4]?.getD 0) = [1,5] by decide] at h4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
    linarith only [h4]
  exact (by decide : (0:Nat) ≠ 4) (unq 0 2 4 5 (by decide) (by decide) (by linarith only [e1, e2, e3, e4])).1

theorem case_20 (u : Nat → ℝ) (cur : current 6 [24,5,10,18,36] u)
    (unq : distinctLengths [24,5,10,18,36] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 2 - u 1) = 0 := by
    rw [show destinations 6 (([24,5,10,18,36] : Graph)[1]?.getD 0) = [0,2] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 3 - u 2) = 0 := by
    rw [show destinations 6 (([24,5,10,18,36] : Graph)[2]?.getD 0) = [1,3] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 1 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 6 (([24,5,10,18,36] : Graph)[3]?.getD 0) = [1,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  have h4 := cur 4 (by decide) (by decide)
  have e4 : (u 2 - u 4) + (u 5 - u 4) = 0 := by
    rw [show destinations 6 (([24,5,10,18,36] : Graph)[4]?.getD 0) = [2,5] by decide] at h4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
    linarith only [h4]
  exact (by decide : (0:Nat) ≠ 4) (unq 0 3 4 5 (by decide) (by decide) (by linarith only [e1, e2, e3, e4])).1

theorem case_21 (u : Nat → ℝ) (cur : current 6 [24,5,10,20,34] u)
    (unq : distinctLengths [24,5,10,20,34] u) : False := by
  have h1 := cur 1 (by decide) (by decide)
  have e1 : (u 0 - u 1) + (u 2 - u 1) = 0 := by
    rw [show destinations 6 (([24,5,10,20,34] : Graph)[1]?.getD 0) = [0,2] by decide] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
    linarith only [h1]
  have h2 := cur 2 (by decide) (by decide)
  have e2 : (u 1 - u 2) + (u 3 - u 2) = 0 := by
    rw [show destinations 6 (([24,5,10,20,34] : Graph)[2]?.getD 0) = [1,3] by decide] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    linarith only [h2]
  have h3 := cur 3 (by decide) (by decide)
  have e3 : (u 2 - u 3) + (u 4 - u 3) = 0 := by
    rw [show destinations 6 (([24,5,10,20,34] : Graph)[3]?.getD 0) = [2,4] by decide] at h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    linarith only [h3]
  have h4 := cur 4 (by decide) (by decide)
  have e4 : (u 1 - u 4) + (u 5 - u 4) = 0 := by
    rw [show destinations 6 (([24,5,10,20,34] : Graph)[4]?.getD 0) = [1,5] by decide] at h4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
    linarith only [h4]
  exact (by decide : (0:Nat) ≠ 4) (unq 0 3 4 5 (by decide) (by decide) (by linarith only [e1, e2, e3, e4])).1

/-- Classification includes all 21 balanced graphs. Nineteen force two equal
signed differences; the two survivors have the displayed relative heights. -/
theorem classify {m : Nat} {g : Graph} (hm : 2 ≤ m) (len : g.length+1=m)
    (rows : rowsFit m 0 g) (size : total m g = 10) (flow : balance m g = true)
    (u : Nat → ℝ) (cur : current m g u) (unq : distinctLengths g u) :
    m = 6 ∧ ((g = [12,9,18,20,34] ∧ 11 * (u 1 - u 0) = 3 * (u 5 - u 0) ∧ 11 * (u 2 - u 0) = 5 * (u 5 - u 0) ∧ 11 * (u 3 - u 0) = 6 * (u 5 - u 0) ∧ 11 * (u 4 - u 0) = 7 * (u 5 - u 0)) ∨
      (g = [12,17,10,18,36] ∧ 11 * (u 1 - u 0) = 4 * (u 5 - u 0) ∧ 11 * (u 2 - u 0) = 5 * (u 5 - u 0) ∧ 11 * (u 3 - u 0) = 6 * (u 5 - u 0) ∧ 11 * (u 4 - u 0) = 8 * (u 5 - u 0))) := by
  have bound := min_edges rows
  have mem := appears len rows size flow
  have vals : m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 := by omega
  rcases vals with rfl | rfl | rfl | rfl | rfl
  · simp [catalog_2] at mem
  · simp [catalog_3] at mem
  · simp [catalog_4] at mem
  · simp only [catalog_5, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact (case_1 u cur unq).elim
    · exact (case_2 u cur unq).elim
    · exact (case_3 u cur unq).elim
    · exact (case_4 u cur unq).elim
  · simp only [catalog_6, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (case_5 u cur unq).elim
    · exact (case_6 u cur unq).elim
    · exact (case_7 u cur unq).elim
    · exact (case_8 u cur unq).elim
    · exact (case_9 u cur unq).elim
    · exact (case_10 u cur unq).elim
    · exact (case_11 u cur unq).elim
    · exact ⟨rfl, Or.inl ⟨rfl, case_12 u cur⟩⟩
    · exact ⟨rfl, Or.inr ⟨rfl, case_13 u cur⟩⟩
    · exact (case_14 u cur unq).elim
    · exact (case_15 u cur unq).elim
    · exact (case_16 u cur unq).elim
    · exact (case_17 u cur unq).elim
    · exact (case_18 u cur unq).elim
    · exact (case_19 u cur unq).elim
    · exact (case_20 u cur unq).elim
    · exact (case_21 u cur unq).elim

end TriangleHeight.Small.Ten

-- TenDirections
namespace TriangleHeight.Small.Ten

open TriangleHeight.Small

/-- In either ten-edge survivor the edge from vertex 0 to vertex 3 has
length 6L/11. Its source is therefore forced by distinct signed lengths. -/
theorem six_from_bottom {L : ℝ} {m : Nat} {g : Graph} (hm : 2 ≤ m)
    (len : g.length+1=m) (rows : rowsFit m 0 g) (size : total m g=10)
    (flow : balance m g=true) (u : Nat → ℝ) (cur : current m g u)
    (unq : distinctLengths g u) (zero : u 0=0) (top : u (m-1)=L) :
    edge g 0 3 ∧ 11*(u 3-u 0)=6*L ∧
    ∀ i j, edge g i j → 11*(u j-u i)=6*L → u i=0 := by
  obtain ⟨rfl, either⟩ := classify hm len rows size flow u cur unq
  have endval : u 5=L := top
  have key : edge g 0 3 ∧ 11*(u 3-u 0)=6*L := by
    rcases either with ⟨rfl,_,_,h3,_⟩ | ⟨rfl,_,_,h3,_⟩ <;>
      exact ⟨by unfold edge; decide, by linarith only [h3,zero,endval]⟩
  refine ⟨key.1, key.2, ?_⟩
  intro i j e len6
  have eq := unq i j 0 3 e key.1 (by linarith only [key.2,len6])
  simpa only [eq.1] using zero

/-- Three complete ten-edge graphs for a common set of signed tile lengths
cannot satisfy the tilewise barycentric identity. All three directions put
the unique 6L/11 tile at base level 0, which would give that tile side L. -/
theorem incompatible_three {E : Type*} {L : ℝ} (pos : 0 < L)
    (m : Fin 3 → Nat) (g : Fin 3 → Graph) (u : Fin 3 → Nat → ℝ)
    (s : E → ℝ) (src dst : Fin 3 → E → Nat)
    (levels : ∀ k, 2 ≤ m k) (len : ∀ k, (g k).length+1=m k)
    (rows : ∀ k, rowsFit (m k) 0 (g k)) (size : ∀ k, total (m k) (g k)=10)
    (flow : ∀ k, balance (m k) (g k)=true)
    (cur : ∀ k, current (m k) (g k) (u k)) (unq : ∀ k, distinctLengths (g k) (u k))
    (zero : ∀ k, u k 0=0) (top : ∀ k, u k (m k-1)=L)
    (tile : ∀ k e, edge (g k) (src k e) (dst k e) ∧ u k (dst k e)-u k (src k e)=s e)
    (all_edges : ∀ i j, edge (g 0) i j → ∃ e, src 0 e=i ∧ dst 0 e=j) :
    ∃ e, u 0 (src 0 e) + u 1 (src 1 e) + u 2 (src 2 e) + s e ≠ L := by
  have fact (k) := six_from_bottom (levels k) (len k) (rows k) (size k) (flow k)
    (u k) (cur k) (unq k) (zero k) (top k)
  obtain ⟨e,hs,hd⟩ := all_edges 0 3 (fact 0).1
  have h0 := (tile 0 e).2
  rw [hs, hd] at h0
  have six : 11*s e=6*L := by linarith only [h0, (fact 0).2.1]
  have base (k) : u k (src k e)=0 := by
    apply (fact k).2.2 _ _ (tile k e).1
    rw [(tile k e).2]
    exact six
  refine ⟨e, ?_⟩
  rw [base 0, base 1, base 2]
  linarith

end TriangleHeight.Small.Ten

-- RawTen
namespace TriangleHeight.Encoding

/-- The order-ten case of R2.H3 from the integer hypotheses of that statement.
The bound on the outer side is unnecessary. Every conserved axis is converted
to a graph by pack_profile, preserving the common index of each tile. -/
theorem raw_ten (L : ℕ) (s : Fin 10 → ℤ) (b : Fin 3 → Fin 10 → ℤ)
    (hL : 0 < L) (distinct : Function.Injective s) (nz : ∀ i, s i ≠ 0)
    (axes : ∀ k,
      (∀ i, 0 ≤ b k i ∧ b k i ≤ (L : ℤ) ∧
        0 ≤ b k i + s i ∧ b k i + s i ≤ (L : ℤ)) ∧
      (∀ t : ℤ,
        (∑ i, if b k i=t then s i else 0) = (if t=0 then (L : ℤ) else 0) ∧
        (∑ i, ((if b k i+s i=t then (1 : ℤ) else 0) -
          (if b k i=t then (1 : ℤ) else 0))) =
          (if t=(L : ℤ) then 1 else 0) - (if t=0 then 1 else 0))) :
    ∃ i, b 0 i + b 1 i + b 2 i + s i ≠ (L : ℤ) := by
  classical
  have positive : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
  let P (k : Fin 3) : Packed 10 (L : ℤ) s (b k) :=
    Classical.choice (pack_profile (by decide) positive distinct nz (axes k).1 (axes k).2)
  have hReal : (0 : ℝ) < ((L : ℤ) : ℝ) := by exact_mod_cast hL
  obtain ⟨i, conflict⟩ := TriangleHeight.Small.Ten.incompatible_three hReal
    (fun k => (P k).m) (fun k => (P k).g) (fun k => (P k).u)
    (fun i => (s i : ℝ)) (fun k => (P k).src) (fun k => (P k).dst)
    (fun k => (P k).enough) (fun k => (P k).len) (fun k => (P k).fit)
    (fun k => (P k).size) (fun k => (P k).balanced) (fun k => (P k).current)
    (fun k => (P k).unique) (fun k => (P k).zero) (fun k => (P k).top)
    (fun k e => ⟨((P k).edge_iff _ _).mpr ⟨e,rfl,rfl⟩, (P k).side e⟩)
    (fun i j => ((P 0).edge_iff i j).mp)
  refine ⟨i, ?_⟩
  intro equation
  apply conflict
  rw [(P 0).base, (P 1).base, (P 2).base]
  exact_mod_cast equation

end TriangleHeight.Encoding

theorem OMA.solution : OMA.R_oeis_a290653_R3.H1 := by
  intro n hn cap dissection
  obtain ⟨L,s,b,pos,inj,nz,_,eq,axes⟩ :=
    TriangleHeight.euclidean_profiles n hn (by omega) dissection
  by_cases h : n ≤ 9
  · exact TriangleHeight.Encoding.no_profile_through_nine hn h (by exact_mod_cast pos)
      inj nz (axes 0).1 (axes 0).2
  have ten : n = 10 := by omega
  subst n
  obtain ⟨i,clash⟩ := TriangleHeight.Encoding.raw_ten L s b pos inj nz axes
  exact clash (eq i)
