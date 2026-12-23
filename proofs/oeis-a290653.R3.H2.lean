import OMAReductions.R_oeis_a290653_R3

-- Credit: @The-Little-Bee (height graphs and checked enumeration with Codex), @queelius (alignment and coordinates)
-- Source: https://oeis.org/A290653 and https://github.com/lefttosolve2/open-math-agents/pull/203778

/-!
Exclude perfect dissections with 11 to 14 tiles (OEIS A290653, R3.H2).
The geometric problem was settled computationally by Drápal and Hämäläinen
(arXiv:0910.5199). The lower bound here uses three directed height graphs.

Slice across each of the three directions. Width and slope at every height
give two balance laws. After integer normalization, each tile is an edge
and signed lengths are distinct. The edge labels are shared across axes.
At most fourteen edges permit at most eight levels. For every possible
outdegree vector a product of polynomials counts the admissible graphs
by an incoming-degree weight. The checked, distinct graphs attain that
count. Harmonicity determines their normalized heights. After collisions
and height reversals are removed, the surviving profiles never satisfy
all the tile equations in three directions. The proof uses no bound on
the original real side and no assumption about the number of symmetries.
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

-- From a dissection to three integer profiles
/-! Combine the oblique chart from @queelius (see Alignment above) with the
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

-- SmallNetworks
/-! Complete enumeration of simple ordered height networks on at most eight levels.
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

def distinctLengths (g : Graph) (u : Nat → ℝ) : Prop :=
  ∀ i j k l, (g[i]?.getD 0).testBit j = true → (g[k]?.getD 0).testBit l = true →
    u j-u i = u l-u k → i=k ∧ j=l

end TriangleHeight.Small

-- HighEnumCore
namespace TriangleHeight.HighEnum
open TriangleHeight.Small

def indeg (g : Graph) (j : Nat) : Nat := g.countP fun b => b.testBit j

def incoming (m : Nat) (g : Graph) : List Nat := (List.range m).map (indeg g)
def degreesOf (m : Nat) (g : Graph) := g.map (degree m)
def targets (m : Nat) (ds : List Nat) : List Nat :=
  (List.range m).map fun j => (ds[j]?.getD 0 + (if j+1=m then 1 else 0)) - (if j=0 then 1 else 0)

theorem targets_eq {m : Nat} {g : Graph} (flow : balance m g = true) :
    targets m (degreesOf m g) = incoming m g := by
  apply List.map_congr_left
  intro j hj
  have h := List.all_eq_true.mp flow j hj
  have d : (degreesOf m g)[j]?.getD 0 = degree m (g[j]?.getD 0) := by
    simp only [degreesOf, List.getElem?_map]
    cases e : g[j]? <;> simp [degree, destinations]
  simp only [beq_iff_eq] at h
  change (degreesOf m g)[j]?.getD 0 + _ - _ = indeg g j
  rw [d, ←h]
  simp [indeg]

def degVectors (m : Nat) : Nat → Nat → List (List Nat)
  | 0,n => if n=0 then [[]] else []
  | k+1,n => ((List.range m).filter (fun d => 2 ≤ d && d+2*k ≤ n)).flatMap fun d =>
      (degVectors m k (n-d)).map (d :: ·)

theorem row_degree {m i b : Nat} (ok : rowOK m i b = true) :
    2 ≤ degree m b ∧ degree m b < m := by
  simp only [rowOK,Bool.and_eq_true] at ok
  refine ⟨of_decide_eq_true ok.1.1.2, ?_⟩
  have hi : i < m := by
    have ex := List.any_eq_true.mp ok.1.2
    obtain ⟨j,hj,lt⟩ := ex
    exact lt_trans (of_decide_eq_true lt) (List.mem_range.mp (List.mem_filter.mp hj).1)
  have ne : (destinations m b).length < (List.range m).length := by
    by_contra! h
    have sub : (destinations m b).Sublist (List.range m) := List.filter_sublist
    have eq := sub.eq_of_length_le h
    have got := (List.mem_filter.mp (show i ∈ destinations m b from eq.symm ▸ List.mem_range.mpr hi)).2
    simp [got] at ok
  simpa [degree] using ne

theorem row_min_total {m i : Nat} {g : Graph} (fit : rowsFit m i g) : 2*g.length ≤ total m g := by
  induction g generalizing i with
  | nil => simp [total]
  | cons b bs ih =>
    obtain ⟨_, ok, tail⟩ := fit
    have hb := (row_degree ok).1
    have ht := ih tail
    change 2*(bs.length+1) ≤ degree m b + total m bs
    omega

theorem degVectors_cover {m i : Nat} {g : Graph} (fit : rowsFit m i g) :
    degreesOf m g ∈ degVectors m g.length (total m g) := by
  induction g generalizing i with
  | nil => simp [total,degreesOf,degVectors]
  | cons b bs ih =>
    obtain ⟨_,ok,rem⟩ := fit
    have d := row_degree ok
    have lo := row_min_total rem
    change degree m b :: degreesOf m bs ∈ degVectors m (bs.length+1) (degree m b+total m bs)
    simp only [degVectors,List.mem_flatMap,List.mem_filter,List.mem_range,
      Bool.and_eq_true,decide_eq_true_eq,List.mem_map]
    refine ⟨degree m b,⟨d.2,d.1,by omega⟩,degreesOf m bs,?_,rfl⟩
    simpa using ih rem

def hit (b j : Nat) := if b.testBit j then 1 else 0

def options (m i d : Nat) :=
  (List.range (2^m)).filter fun b => rowOK m i b && degree m b == d

theorem cap_value (m : Nat) (g : Graph) (j : Nat) (lt : j < m) :
    (incoming m g)[j]?.getD 0 = indeg g j := by
  simp [incoming,lt]

theorem indeg_cons (b : Nat) (g : Graph) (j : Nat) :
    indeg (b::g) j = indeg g j + hit b j := by
  simp [indeg,List.countP_cons,hit]

end TriangleHeight.HighEnum

-- HighEnumFast
namespace TriangleHeight.HighEnum
open TriangleHeight.Small

/-- Precompute the row options once per height and degree. -/
def optionsFor (m : Nat) : Nat → List Nat → List (List Nat)
  | _, [] => []
  | i,d::ds => options m i d :: optionsFor m (i+1) ds

end TriangleHeight.HighEnum

-- GraphWeight
namespace TriangleHeight.HighCount
open TriangleHeight.Small TriangleHeight.HighEnum

/-- Sum one contribution per destination column. The weights can be arbitrary:
only the finite digit check uses their concrete mixed-radix values. -/
def columns : List Nat → Nat → (Nat → Nat) → Nat
  | [], _, _ => 0
  | w :: ws, i, f => w * f i + columns ws (i+1) f

def maskCode (ws : List Nat) (b : Nat) := columns ws 0 (hit b)
def targetCode (ws caps : List Nat) := columns ws 0 fun j => caps[j]?.getD 0

private theorem columns_zero (ws : List Nat) (i : Nat) :
    columns ws i (fun _ => 0) = 0 := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih => simp [columns,ih]

private theorem cols_add (ws : List Nat) (i : Nat) (f h : Nat → Nat) :
    columns ws i (fun j => f j+h j) = columns ws i f + columns ws i h := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih => simp only [columns,Nat.mul_add,ih]; omega

private theorem weighted_columns (ws : List Nat) (g : Graph) :
    (g.map (maskCode ws)).sum = columns ws 0 (indeg g) := by
  induction g with
  | nil => exact (columns_zero ws 0).symm
  | cons b g ih =>
    have e : indeg (b::g) = fun j => indeg g j + hit b j := funext (indeg_cons b g)
    rw [e,cols_add,List.map_cons,List.sum_cons,ih]
    exact Nat.add_comm _ _

private theorem congr_columns (ws : List Nat) {i : Nat} {f h : Nat → Nat}
    (same : ∀ j, i ≤ j → j < i+ws.length → f j = h j) :
    columns ws i f = columns ws i h := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih =>
    simp only [columns]
    rw [same i (by omega) (by simp), ih (i:=i+1) (by
      intro j lo hi
      apply same j <;> simp_all only [List.length_cons] <;> omega)]

theorem weight_from_balance {m : Nat} {g : Graph} (ws : List Nat) (hws : ws.length=m)
    (flow : balance m g=true) :
    (g.map (maskCode ws)).sum = targetCode ws (targets m (degreesOf m g)) := by
  rw [weighted_columns,targets_eq flow]
  apply congr_columns
  intro j _ hi
  exact (cap_value m g j (by omega)).symm

theorem choices_from_fit {m i : Nat} {g : Graph} (fit : rowsFit m i g) :
    List.Forall₂ (fun b allowed => b ∈ allowed) g (optionsFor m i (degreesOf m g)) := by
  induction g generalizing i with
  | nil => exact .nil
  | cons b g ih =>
    obtain ⟨bound,ok,rest⟩ := fit
    exact .cons (List.mem_filter.mpr ⟨List.mem_range.mpr bound, by simp [ok]⟩) (ih rest)

end TriangleHeight.HighCount

-- PackedCount
namespace TriangleHeight.HighCount
open TriangleHeight.Small TriangleHeight.HighEnum

def valuation (B : Nat) (xs : List Nat) : Nat := (xs.map (B ^ ·)).sum

def shift : List Nat → List Nat
  | [] => []
  | 0 :: xs => shift xs
  | (n+1) :: xs => n :: shift xs

theorem shift_len (xs : List Nat) : (shift xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [shift]
  | cons a xs ih => cases a <;> simp [shift] <;> omega

theorem shift_count (xs : List Nat) (k : Nat) : (shift xs).count k = xs.count (k+1) := by
  induction xs with
  | nil => simp [shift]
  | cons a xs ih =>
    cases a <;> simp [shift, List.count_cons, ih]

theorem head_digit (B : Nat) (xs : List Nat) :
    valuation B xs = xs.count 0 + B * valuation B (shift xs) := by
  induction xs with
  | nil => simp [valuation,shift]
  | cons a xs ih =>
    have step : valuation B (a::xs) = B^a + valuation B xs := rfl
    rw [step, ih]
    cases a with
    | zero => simp [shift]; omega
    | succ a =>
      change _ = _ + B * (B^a + valuation B (shift xs))
      simp [Nat.pow_succ, Nat.mul_add]; ac_rfl

theorem read_digit {B : Nat} (xs : List Nat) (small : xs.length < B) (k : Nat) :
    valuation B xs / B^k % B = xs.count k := by
  induction k generalizing xs with
  | zero =>
    have less : xs.count 0 < B := lt_of_le_of_lt (List.count_le_length ..) small
    simp only [Nat.pow_zero, Nat.div_one]
    rw [head_digit, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt less]
  | succ k ih =>
    have pos : 0 < B := by omega
    have less : xs.count 0 < B := lt_of_le_of_lt (List.count_le_length ..) small
    have div : valuation B xs / B = valuation B (shift xs) := by
      rw [head_digit,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt less,Nat.zero_add]
    rw [Nat.pow_succ', ←Nat.div_div_eq_div_mul,div,
      ih (shift xs) (lt_of_le_of_lt (shift_len xs) small),shift_count]

def choices : List (List Nat) → List Graph
  | [] => [[]]
  | row :: rows => row.flatMap fun b => (choices rows).map (b :: ·)

def code (w : Nat → Nat) (g : Graph) := (g.map w).sum

def product (B : Nat) (w : Nat → Nat) (rows : List (List Nat)) :=
  (rows.map (fun row => (row.map (fun b => B^(w b))).sum)).prod

private theorem append_val (B : Nat) (l r : List Nat) :
    valuation B (l++r) = valuation B l + valuation B r := by simp [valuation]

private theorem inc_val (B a : Nat) (l : List Nat) :
    valuation B (l.map (a+·)) = B^a * valuation B l := by
  induction l with
  | nil => simp [valuation]
  | cons b bs h =>
    change B^(a+b) + valuation B (bs.map (a+·)) = B^a * (B^b+valuation B bs)
    rw [Nat.pow_add,h,Nat.mul_add]

theorem product_value (B : Nat) (w : Nat → Nat) (rows : List (List Nat)) :
    product B w rows = valuation B ((choices rows).map (code w)) := by
  induction rows with
  | nil => simp [choices,product,code,valuation]
  | cons row rows ih =>
    change _ * product B w rows = _
    rw [ih]
    induction row with
    | nil => simp [choices,valuation]
    | cons b rest hr =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      simp only [choices,List.flatMap_cons,List.map_append,append_val] at hr ⊢
      rw [hr]
      congr 1
      rw [←inc_val]
      congr 1
      simp [List.map_map,Function.comp_def,code]

theorem choices_len (rows : List (List Nat)) :
    (choices rows).length = (rows.map List.length).prod := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    change (row.flatMap _).length = row.length * _
    induction row with
    | nil => simp
    | cons b row h => simp [h,ih,Nat.succ_mul,List.flatMap_cons]; exact Nat.add_comm _ _

def allowed : List (List Nat) → Graph → Bool
  | [], [] => true
  | row :: rows, b :: g => row.contains b && allowed rows g
  | _, _ => false

theorem allowed_iff {rows : List (List Nat)} {g : Graph} :
    allowed rows g = true ↔ g ∈ choices rows := by
  induction rows generalizing g with
  | nil => cases g <;> simp [allowed,choices]
  | cons row rows ih =>
    cases g with
    | nil => simp [allowed,choices,List.mem_flatMap,List.mem_map]
    | cons b g =>
      simp [allowed,choices,List.mem_flatMap,List.mem_map,ih]

theorem mem_choices_of_forall₂ {g : Graph} {rows : List (List Nat)}
    (ok : List.Forall₂ (fun b row => b ∈ row) g rows) : g ∈ choices rows := by
  induction ok with
  | nil => simp [choices]
  | cons hb _ ih => exact List.mem_flatMap.mpr ⟨_, hb, List.mem_map.mpr ⟨_, ih, rfl⟩⟩

private theorem count_mapped {α : Type} (l : List α) (f : α → Nat) (k : Nat) :
    (l.map f).count k = (l.filter (fun a => f a == k)).length := by
  induction l with
  | nil => rfl
  | cons a l h =>
    by_cases eq : f a = k <;> simp [eq, h]

/-- Cardinality saturation permits any candidate with the prescribed code to
be recovered from the explicit table without enumerating the Cartesian product. -/
theorem covers {B k : Nat} {w : Nat → Nat} {rows : List (List Nat)} {ref : List Graph}
    (size : (rows.map List.length).prod < B) (unique : ref.Nodup)
    (inside : ∀ g ∈ ref, g ∈ choices rows ∧ code w g = k)
    (sat : ref.length = product B w rows / B^k % B)
    {g : Graph} (member : g ∈ choices rows) (tag : code w g = k) : g ∈ ref := by
  let full := (choices rows).filter fun x => code w x == k
  have lim : ((choices rows).map (code w)).length < B := by
    simpa only [List.length_map,choices_len] using size
  have card : ref.length = full.length := by
    rw [sat,product_value,read_digit _ lim,count_mapped]
  by_contra absent
  have nodup : (g::ref).Nodup := List.nodup_cons.mpr ⟨absent,unique⟩
  have sub : g::ref ⊆ full := by
    intro a ha
    rcases List.mem_cons.mp ha with hg | hr
    · subst a; exact List.mem_filter.mpr ⟨member,beq_iff_eq.mpr tag⟩
    · obtain ⟨hm,hk⟩ := inside a hr
      exact List.mem_filter.mpr ⟨hm,beq_iff_eq.mpr hk⟩
  have le := (nodup.subperm sub).length_le
  simp only [List.length_cons] at le
  omega

end TriangleHeight.HighCount

-- CheckedGroup
namespace TriangleHeight.HighCount
open TriangleHeight.Small TriangleHeight.HighEnum

/-- Strictly increasing labels certify distinctness. No injectivity of this
particular labeling outside the checked list is needed. -/
def label (g : Graph) := g.foldl (fun acc x => 256 * acc + x) 0

structure Good (rows : List (List Nat)) (w : Nat → Nat) (k lo hi : Nat)
    (gs : List Graph) : Prop where
  unique : gs.Nodup
  inside : ∀ g ∈ gs, g ∈ choices rows ∧ code w g = k
  bounds : ∀ g ∈ gs, lo ≤ label g ∧ label g < hi

def testGroup (rows : List (List Nat)) (w : Nat → Nat) (k hi : Nat) :
    Nat → List Graph → Bool
  | _, [] => true
  | lo, g :: gs =>
    lo ≤ label g && label g < hi && allowed rows g && code w g == k &&
    testGroup rows w k hi (label g + 1) gs

theorem good_of_test {rows w k lo hi gs} (ok : testGroup rows w k hi lo gs = true) :
    Good rows w k lo hi gs := by
  induction gs generalizing lo with
  | nil => exact ⟨.nil, by simp, by simp⟩
  | cons g gs ih =>
    simp only [testGroup,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨hl,hu⟩,ha⟩,hc⟩,tail⟩ := ok
    have t := ih tail
    refine ⟨List.nodup_cons.mpr ⟨?_,t.unique⟩,?_,?_⟩
    · intro hg
      have := (t.bounds _ hg).1
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact ⟨allowed_iff.mp ha,hc⟩
      · exact t.inside _ h
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact ⟨hl,hu⟩
      · have := t.bounds _ h
        omega

theorem good_append {rows w k lo mid hi a b}
    (x : Good rows w k lo mid a) (y : Good rows w k mid hi b)
    (le : lo ≤ mid) (ge : mid ≤ hi) : Good rows w k lo hi (a ++ b) := by
  refine ⟨List.nodup_append.mpr ⟨x.unique,y.unique,?_⟩,?_,?_⟩
  · intro g ha x' hb eq
    subst x'
    have := (x.bounds _ ha).2
    have := (y.bounds _ hb).1
    omega
  · intro g hg
    exact (List.mem_append.mp hg).elim (x.inside g) (y.inside g)
  · intro g hg
    rcases List.mem_append.mp hg with ha | hb
    · have := x.bounds _ ha
      omega
    · have := y.bounds _ hb
      omega

/-- Only the coefficients for the prescribed incoming degrees matter. The
base exceeds the whole Cartesian product, so no coefficient can carry. -/
theorem from_digit {m : Nat} {ds ws : List Nat} {rows : List (List Nat)}
    {k lo hi B : Nat} {ref : List Graph}
    (len : ws.length=m) (opts : optionsFor m 0 ds = rows)
    (target : targetCode ws (targets m ds) = k)
    (size : (rows.map List.length).prod < B)
    (ok : Good rows (maskCode ws) k lo hi ref)
    (sat : ref.length = product B (maskCode ws) rows / B^k % B)
    {g : Graph} (fit : rowsFit m 0 g) (flow : balance m g = true)
    (degrees : degreesOf m g = ds) : g ∈ ref := by
  have member := mem_choices_of_forall₂ (choices_from_fit fit)
  rw [degrees,opts] at member
  have tag := weight_from_balance ws len flow
  rw [degrees,target] at tag
  exact covers size ok.unique ok.inside sat member tag

end TriangleHeight.HighCount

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

/-- Slope and width balance on a normalized axis. -/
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

-- AxisPotential
namespace TriangleHeight.HighClass
open TriangleHeight.Small TriangleHeight.Encoding

def neighbors (m : Nat) (g : Graph) (i : Nat) := destinations m (g[i]?.getD 0)
def zval (h : List Int) (i : Nat) := h[i]?.getD 0

def interiorChecks (m : Nat) (g : Graph) (h : List Int) : Bool :=
  (List.range m).all fun i =>
    !(0 < i && i+1 < m) ||
    ((neighbors m g i).any (fun j => i < j) &&
      ((neighbors m g i).map (fun j => zval h j-zval h i)).sum == 0)

private theorem dest_lt {m i j : Nat} {g : Graph} (mem : j∈neighbors m g i) : j < m := by
  exact List.mem_range.mp (List.mem_filter.mp mem).1

private theorem maximum_nonpositive {m : Nat} {g : Graph} (hm:2 ≤ m)
    (w : Nat → ℝ) (bot : w 0=0) (top : w (m-1)=0)
    (up : ∀ i, 0 < i → i+1 < m → ∃ j∈neighbors m g i, i < j)
    (cur : ∀ i, 0 < i → i+1 < m → ((neighbors m g i).map (fun j => w j-w i)).sum=0)
    (j : Nat) (hj : j < m) : w j≤0 := by
  classical
  by_contra! h
  obtain ⟨a, ha, hmax⟩ := (Finset.range m).exists_max_image w ⟨j,Finset.mem_range.mpr hj⟩
  let tops := (Finset.range m).filter (fun k => w k = w a)
  have nonempty : tops.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  let k := tops.max' nonempty
  have mem : k∈tops := tops.max'_mem nonempty
  have hk := (Finset.mem_filter.mp mem).2
  have hklt : k < m := Finset.mem_range.mp (Finset.mem_filter.mp mem).1
  have best (t : Nat) (ht:t < m) : w t ≤ w k := hk ▸ hmax t (Finset.mem_range.mpr ht)
  have pos : 0 < w k := h.trans_le (best j hj)
  have nbot : k≠0 := fun eq => by rw [eq,bot] at pos; exact (lt_irrefl _ pos)
  have ntop : k≠m-1 := fun eq => by rw [eq,top] at pos; exact (lt_irrefl _ pos)
  obtain ⟨t,ht,hkt⟩ := up k (by omega) (by omega)
  have strict : w t < w k := by
    refine lt_of_le_of_ne (best t (dest_lt ht)) ?_
    intro eq
    have mt : t∈tops := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (dest_lt ht),eq.trans hk⟩
    exact (not_le_of_gt hkt) (tops.le_max' _ mt)
  have bad := List.sum_lt_sum (l:=neighbors m g k) (fun t => w t-w k) (fun _ => (0:ℝ))
    (fun t hh => sub_nonpos.mpr (best t (dest_lt hh))) ⟨t,ht,sub_neg.mpr strict⟩
  rw [cur k (by omega) (by omega)] at bad
  simp at bad

private theorem sum_combine (l : List Nat) (f v : Nat → ℝ) (A B : ℝ) :
    (l.map (fun i => A*f i-B*v i)).sum = A*(l.map f).sum-B*(l.map v).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem cast_sum (l : List Nat) (f : Nat → Int) :
    (l.map (fun i => (f i : ℝ))).sum = ((l.map f).sum : Int) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- Checking one integer harmonic vector suffices even when its computed heights
are unordered: the actual real heights are forced by their two endpoint values. -/
theorem scaled_height {n : Nat} {L : Int} {s b : Fin n → Int}
    (P : Packed n L s b) (h : List Int)
    (bot : zval h 0=0) (hc : interiorChecks P.m P.g h=true) (i : Nat) (hi:i < P.m) :
    (zval h (P.m-1):ℝ) * P.u i = (L:ℝ) * (zval h i:ℝ) := by
  let D : ℝ := zval h (P.m-1)
  let w (i : Nat) := D*P.u i-(L:ℝ)*(zval h i:ℝ)
  have inner (i : Nat) (lo:0 < i) (up:i+1 < P.m) :
      (∃ j∈neighbors P.m P.g i, i < j) ∧
      ((neighbors P.m P.g i).map (fun j => zval h j-zval h i)).sum=0 := by
    have hh := List.all_eq_true.mp hc i (List.mem_range.mpr (by omega))
    simpa [lo,up,List.any_eq_true] using hh
  have first : w 0=0 := by simp [w, P.zero, bot]
  have final : w (P.m-1)=0 := by simp [w, D, P.top, mul_comm]
  have hs (i : Nat) (lo:0 < i) (up:i+1 < P.m) :
      ((neighbors P.m P.g i).map (fun j => w j-w i)).sum=0 := by
    let v (j : Nat) := zval h j-zval h i
    have hv : ((neighbors P.m P.g i).map (fun j => (v j : ℝ))).sum=0 := by
      rw [cast_sum]; exact_mod_cast (inner i lo up).2
    have hu := P.current i lo up
    change ((neighbors P.m P.g i).map (fun j => _)).sum=0 at hu
    calc
      _ = ((neighbors P.m P.g i).map (fun j => D*(P.u j-P.u i)-(L:ℝ)*(v j:ℝ))).sum := by
        congr 1; apply List.map_congr_left; intro j _; simp [w,v]; ring
      _ = _ := by rw [sum_combine,hu,hv]; ring
  have wu := maximum_nonpositive P.enough w first final (fun j hj h => (inner j hj h).1) hs i hi
  have wn (i : Nat) (lo:0 < i) (up:i+1 < P.m) :
      ((neighbors P.m P.g i).map (fun j => -w j- -w i)).sum=0 := by
    calc
      _ = ((neighbors P.m P.g i).map (fun j => (-1:ℝ)*(w j-w i)-0*(0:ℝ))).sum := by
        congr 1; apply List.map_congr_left; intro j _; ring
      _ = _ := by rw [sum_combine,hs i lo up]; ring
  have wl := maximum_nonpositive P.enough (fun j => -w j) (by simp [first]) (by simp [final])
    (fun j hj h => (inner j hj h).1) wn i hi
  change _-_≤0 at wu
  change -(_-_)≤0 at wl
  dsimp [D] at *
  linarith

end TriangleHeight.HighClass

-- ProfileCertificate
namespace HeightProfileCertificate

structure HeightRow where
  order : Nat
  outer : Int
  signed : List Int
  bases : List (List Int)

def shape (g : HeightRow) : Bool :=
  2 ≤ g.order && g.order ≤ 14 && g.signed.length == g.order &&
    g.bases.all (fun b => b.length == g.order)

/-- Each row lists the possible bases in increasing order of signed length. -/
def groups : List HeightRow := [
  ⟨12, 18, [-7, -4, -3, -2, -1, 1, 2, 3, 5, 6, 7, 11], [[7, 7, 3, 5, 6, 6, 5, 3, 0, 0, 0, 7]]⟩,
  ⟨12, 19, [-8, -4, -3, -2, -1, 1, 2, 4, 5, 6, 8, 11], [[8, 4, 8, 6, 5, 5, 6, 4, 0, 0, 0, 8]]⟩,
  ⟨12, 19, [-7, -5, -3, -2, -1, 1, 2, 3, 5, 7, 8, 11], [[7, 14, 11, 9, 8, 8, 9, 11, 14, 7, 0, 0], [12, 5, 8, 10, 11, 11, 10, 8, 5, 12, 0, 0]]⟩,
  ⟨12, 19, [-6, -5, -4, -3, -2, 2, 3, 4, 5, 6, 9, 10], [[6, 14, 10, 9, 12, 12, 9, 10, 14, 6, 0, 0], [13, 5, 9, 10, 7, 7, 10, 9, 5, 13, 0, 0]]⟩,
  ⟨12, 20, [-7, -6, -3, -2, -1, 1, 2, 3, 6, 7, 9, 11], [[7, 14, 11, 9, 8, 8, 9, 11, 14, 7, 0, 0], [13, 6, 9, 11, 12, 12, 11, 9, 6, 13, 0, 0]]⟩,
  ⟨12, 21, [-8, -5, -4, -2, -1, 1, 2, 4, 5, 8, 10, 11], [[8, 16, 12, 10, 11, 11, 10, 12, 16, 8, 0, 0], [13, 5, 9, 11, 10, 10, 11, 9, 5, 13, 0, 0]]⟩,
  ⟨13, 23, [-11, -5, -3, -2, -1, 1, 2, 3, 4, 5, 7, 11, 12], [[11, 18, 15, 13, 12, 12, 13, 15, 11, 18, 11, 0, 0], [12, 7, 4, 2, 1, 1, 2, 4, 0, 7, 0, 12, 0]]⟩,
  ⟨13, 24, [-11, -6, -3, -2, -1, 1, 2, 3, 4, 6, 7, 11, 13], [[11, 18, 15, 13, 12, 12, 13, 15, 11, 18, 11, 0, 0], [13, 7, 4, 2, 1, 1, 2, 4, 0, 7, 0, 13, 0]]⟩,
  ⟨13, 24, [-11, -5, -4, -2, -1, 1, 2, 3, 4, 5, 8, 11, 13], [[11, 19, 15, 13, 14, 14, 13, 11, 15, 19, 11, 0, 0], [13, 8, 4, 2, 3, 3, 2, 0, 4, 8, 0, 13, 0]]⟩,
  ⟨13, 24, [-9, -7, -6, -4, -1, 1, 4, 5, 6, 7, 8, 9, 11], [[15, 7, 6, 11, 7, 6, 11, 6, 0, 0, 7, 15, 0]]⟩,
  ⟨13, 24, [-8, -6, -5, -4, -3, 1, 3, 4, 5, 6, 7, 11, 13], [[11, 6, 11, 7, 3, 6, 3, 7, 6, 0, 0, 0, 11]]⟩,
  ⟨13, 24, [-7, -6, -5, -4, -3, -1, 3, 4, 5, 6, 8, 11, 13], [[11, 11, 5, 4, 8, 5, 8, 4, 0, 5, 0, 0, 11]]⟩,
  ⟨13, 25, [-11, -7, -3, -2, -1, 1, 2, 3, 5, 6, 7, 11, 14], [[11, 18, 14, 16, 17, 17, 16, 14, 11, 11, 18, 0, 0], [14, 7, 3, 5, 6, 6, 5, 3, 0, 0, 7, 14, 0]]⟩,
  ⟨13, 25, [-11, -6, -4, -2, -1, 1, 2, 3, 4, 6, 8, 11, 14], [[11, 19, 15, 13, 14, 14, 13, 11, 15, 19, 11, 0, 0], [14, 8, 4, 2, 3, 3, 2, 0, 4, 8, 0, 14, 0]]⟩,
  ⟨13, 26, [-13, -5, -4, -3, -2, 2, 3, 4, 5, 7, 9, 10, 13], [[13, 5, 9, 10, 7, 7, 10, 9, 5, 0, 0, 0, 13]]⟩,
  ⟨13, 26, [-11, -7, -4, -2, -1, 1, 2, 3, 4, 7, 9, 10, 15], [[11, 7, 11, 9, 10, 10, 9, 7, 7, 0, 0, 0, 11]]⟩,
  ⟨13, 27, [-11, -8, -4, -2, -1, 1, 2, 4, 5, 6, 8, 11, 16], [[11, 19, 15, 17, 16, 16, 17, 15, 11, 11, 19, 0, 0], [16, 8, 4, 6, 5, 5, 6, 4, 0, 0, 8, 16, 0]]⟩,
  ⟨13, 28, [-14, -7, -3, -2, -1, 1, 2, 3, 7, 8, 9, 11, 14], [[14, 7, 11, 9, 8, 8, 9, 11, 7, 0, 0, 0, 14]]⟩,
  ⟨14, 29, [-9, -7, -6, -5, -4, -1, 1, 4, 5, 6, 7, 9, 13, 16], [[9, 16, 23, 18, 13, 17, 17, 13, 18, 23, 16, 9, 0, 0], [20, 13, 6, 11, 16, 12, 12, 16, 11, 6, 13, 20, 0, 0]]⟩,
  ⟨14, 30, [-12, -7, -4, -3, -2, -1, 1, 2, 3, 5, 7, 11, 12, 18], [[12, 19, 19, 15, 17, 18, 18, 17, 15, 12, 12, 19, 0, 0], [18, 7, 7, 3, 5, 6, 6, 5, 3, 0, 0, 7, 18, 0]]⟩,
  ⟨14, 31, [-13, -7, -5, -4, -3, -1, 3, 4, 5, 6, 7, 8, 13, 18], [[13, 24, 18, 17, 21, 18, 21, 17, 13, 18, 24, 13, 0, 0], [18, 11, 5, 4, 8, 5, 8, 4, 0, 5, 11, 0, 18, 0]]⟩,
  ⟨14, 31, [-13, -7, -4, -3, -2, -1, 1, 2, 3, 6, 7, 11, 13, 18], [[13, 20, 20, 16, 18, 19, 19, 18, 16, 13, 13, 20, 0, 0], [18, 7, 7, 3, 5, 6, 6, 5, 3, 0, 0, 7, 18, 0]]⟩,
  ⟨14, 31, [-12, -7, -5, -3, -2, -1, 1, 2, 3, 5, 8, 11, 12, 19], [[12, 12, 5, 8, 10, 11, 11, 10, 8, 5, 0, 0, 0, 12]]⟩,
  ⟨14, 32, [-13, -8, -6, -4, -3, 1, 3, 4, 5, 6, 7, 8, 13, 19], [[13, 24, 19, 20, 16, 19, 16, 20, 19, 13, 13, 24, 0, 0], [19, 11, 6, 7, 3, 6, 3, 7, 6, 0, 0, 11, 19, 0]]⟩,
  ⟨14, 32, [-13, -8, -4, -3, -2, -1, 1, 2, 4, 5, 8, 11, 13, 19], [[13, 21, 17, 21, 19, 18, 18, 19, 17, 13, 13, 21, 0, 0], [19, 8, 4, 8, 6, 5, 5, 6, 4, 0, 0, 8, 19, 0]]⟩,
  ⟨14, 32, [-13, -6, -5, -4, -3, -2, 2, 3, 4, 5, 9, 10, 13, 19], [[13, 13, 5, 9, 10, 7, 7, 10, 9, 5, 0, 0, 0, 13]]⟩,
  ⟨14, 32, [-12, -11, -8, -5, -2, 2, 3, 5, 7, 8, 9, 11, 12, 13], [[20, 11, 8, 13, 13, 11, 8, 8, 13, 0, 11, 0, 20, 0]]⟩,
  ⟨14, 32, [-12, -8, -5, -3, -2, -1, 1, 2, 3, 5, 8, 12, 13, 19], [[12, 24, 19, 16, 14, 13, 13, 14, 16, 19, 24, 12, 0, 0], [20, 8, 13, 16, 18, 19, 19, 18, 16, 13, 8, 20, 0, 0]]⟩,
  ⟨14, 32, [-11, -8, -6, -5, -4, -1, 1, 4, 6, 7, 8, 9, 15, 17], [[15, 8, 15, 9, 4, 9, 8, 4, 9, 8, 0, 0, 0, 15]]⟩,
  ⟨14, 32, [-10, -9, -8, -7, -4, 1, 3, 4, 7, 8, 9, 10, 13, 15], [[10, 9, 17, 17, 13, 9, 10, 13, 10, 9, 0, 0, 0, 17]]⟩,
  ⟨14, 32, [-10, -8, -7, -5, -4, -1, 1, 4, 5, 7, 8, 10, 15, 17], [[10, 24, 17, 15, 20, 16, 16, 20, 15, 17, 24, 10, 0, 0], [22, 8, 15, 17, 12, 16, 16, 12, 17, 15, 8, 22, 0, 0]]⟩,
  ⟨14, 32, [-9, -8, -7, -6, -4, -3, 3, 4, 6, 7, 8, 9, 15, 17], [[9, 17, 25, 15, 21, 18, 18, 21, 15, 25, 17, 9, 0, 0], [23, 15, 7, 17, 11, 14, 14, 11, 17, 7, 15, 23, 0, 0]]⟩,
  ⟨14, 32, [-9, -8, -7, -6, -4, -1, 1, 4, 5, 6, 8, 11, 15, 17], [[15, 15, 7, 6, 11, 7, 6, 11, 6, 0, 7, 0, 0, 15]]⟩,
  ⟨14, 32, [-9, -8, -7, -6, -4, -1, 1, 4, 6, 7, 8, 9, 13, 19], [[9, 17, 25, 19, 13, 18, 18, 13, 19, 25, 17, 9, 0, 0], [23, 15, 7, 13, 19, 14, 14, 19, 13, 7, 15, 23, 0, 0]]⟩,
  ⟨14, 33, [-14, -8, -4, -3, -2, -1, 1, 2, 4, 6, 8, 11, 14, 19], [[14, 22, 18, 22, 20, 19, 19, 20, 18, 14, 14, 22, 0, 0], [19, 8, 4, 8, 6, 5, 5, 6, 4, 0, 0, 8, 19, 0]]⟩,
  ⟨14, 33, [-14, -7, -6, -5, -3, 1, 3, 4, 5, 6, 7, 9, 14, 19], [[14, 26, 20, 19, 23, 19, 23, 19, 14, 20, 26, 14, 0, 0], [19, 12, 6, 5, 9, 5, 9, 5, 0, 6, 12, 0, 19, 0]]⟩,
  ⟨14, 33, [-14, -7, -5, -3, -2, -1, 1, 2, 3, 7, 8, 11, 14, 19], [[14, 7, 14, 11, 9, 8, 8, 9, 11, 7, 0, 0, 0, 14]]⟩,
  ⟨14, 33, [-14, -6, -5, -4, -3, -2, 2, 3, 4, 6, 9, 10, 14, 19], [[14, 6, 14, 10, 9, 12, 12, 9, 10, 6, 0, 0, 0, 14]]⟩,
  ⟨14, 33, [-13, -7, -6, -3, -2, -1, 1, 2, 3, 6, 9, 11, 13, 20], [[13, 13, 6, 9, 11, 12, 12, 11, 9, 6, 0, 0, 0, 13]]⟩,
  ⟨14, 33, [-13, -7, -5, -4, -3, -2, 2, 3, 4, 5, 7, 13, 16, 17], [[13, 26, 21, 17, 16, 19, 19, 16, 17, 21, 26, 13, 0, 0], [20, 7, 12, 16, 17, 14, 14, 17, 16, 12, 7, 20, 0, 0]]⟩,
  ⟨14, 33, [-10, -9, -7, -5, -4, -1, 1, 4, 5, 7, 9, 10, 16, 17], [[10, 24, 17, 15, 20, 16, 16, 20, 15, 17, 24, 10, 0, 0], [23, 9, 16, 18, 13, 17, 17, 13, 18, 16, 9, 23, 0, 0]]⟩,
  ⟨14, 33, [-10, -8, -7, -6, -4, -1, 1, 4, 6, 7, 8, 10, 14, 19], [[10, 18, 26, 20, 14, 19, 19, 14, 20, 26, 18, 10, 0, 0], [23, 15, 7, 13, 19, 14, 14, 19, 13, 7, 15, 23, 0, 0]]⟩,
  ⟨14, 34, [-14, -7, -6, -3, -2, -1, 1, 2, 3, 7, 9, 11, 14, 20], [[14, 7, 14, 11, 9, 8, 8, 9, 11, 7, 0, 0, 0, 14]]⟩,
  ⟨14, 34, [-13, -8, -5, -4, -2, -1, 1, 2, 4, 5, 10, 11, 13, 21], [[13, 13, 5, 9, 11, 10, 10, 11, 9, 5, 0, 0, 0, 13]]⟩,
  ⟨14, 35, [-15, -9, -4, -3, -2, -1, 1, 2, 4, 7, 9, 11, 16, 19], [[15, 26, 19, 19, 17, 16, 16, 17, 15, 19, 26, 15, 0, 0]]⟩,
  ⟨14, 35, [-14, -8, -5, -4, -3, -2, 2, 3, 4, 6, 8, 13, 17, 18], [[14, 22, 22, 18, 17, 20, 20, 17, 18, 14, 14, 22, 0, 0]]⟩,
  ⟨14, 35, [-13, -12, -8, -6, -3, 2, 3, 6, 8, 9, 10, 12, 13, 14], [[22, 12, 14, 6, 9, 12, 9, 6, 14, 0, 12, 0, 22, 0]]⟩,
  ⟨14, 35, [-13, -11, -9, -6, -1, 1, 2, 6, 7, 9, 10, 11, 13, 16], [[22, 11, 9, 16, 10, 10, 9, 16, 9, 0, 0, 11, 22, 0]]⟩,
  ⟨14, 35, [-13, -11, -6, -4, -3, 1, 3, 4, 5, 6, 7, 11, 16, 19], [[13, 24, 19, 20, 16, 19, 16, 20, 19, 13, 13, 24, 0, 0]]⟩,
  ⟨14, 35, [-13, -11, -5, -4, -3, -1, 3, 4, 5, 6, 8, 11, 17, 18], [[13, 24, 18, 17, 21, 18, 21, 17, 13, 18, 13, 24, 0, 0]]⟩,
  ⟨14, 35, [-13, -10, -8, -6, -2, -1, 1, 6, 8, 9, 10, 12, 13, 16], [[22, 10, 8, 16, 10, 9, 9, 16, 8, 0, 0, 10, 22, 0]]⟩,
  ⟨14, 35, [-13, -9, -6, -3, -2, -1, 1, 2, 3, 6, 9, 13, 15, 20], [[13, 26, 20, 17, 15, 14, 14, 15, 17, 20, 26, 13, 0, 0], [22, 9, 15, 18, 20, 21, 21, 20, 18, 15, 9, 22, 0, 0]]⟩,
  ⟨14, 35, [-13, -9, -5, -4, -3, -2, 2, 3, 4, 5, 9, 13, 16, 19], [[13, 26, 21, 17, 16, 19, 19, 16, 17, 21, 26, 13, 0, 0], [22, 9, 14, 18, 19, 16, 16, 19, 18, 14, 9, 22, 0, 0]]⟩,
  ⟨14, 35, [-13, -8, -6, -4, -3, -2, 2, 3, 4, 5, 8, 14, 17, 18], [[13, 21, 21, 17, 18, 15, 15, 18, 17, 13, 13, 21, 0, 0]]⟩,
  ⟨14, 35, [-12, -11, -5, -3, -2, -1, 1, 2, 3, 5, 11, 12, 16, 19], [[12, 24, 19, 16, 14, 13, 13, 14, 16, 19, 24, 12, 0, 0], [23, 11, 16, 19, 21, 22, 22, 21, 19, 16, 11, 23, 0, 0]]⟩,
  ⟨14, 35, [-12, -9, -6, -5, -4, -2, 2, 4, 5, 6, 9, 12, 17, 18], [[12, 26, 18, 17, 22, 24, 24, 22, 17, 18, 26, 12, 0, 0], [23, 9, 17, 18, 13, 11, 11, 13, 18, 17, 9, 23, 0, 0]]⟩,
  ⟨14, 35, [-12, -8, -7, -6, -4, -1, 1, 4, 6, 8, 9, 10, 16, 19], [[16, 8, 16, 10, 4, 9, 9, 4, 10, 8, 0, 0, 0, 16]]⟩,
  ⟨14, 35, [-11, -10, -6, -4, -3, -2, 2, 3, 4, 6, 10, 11, 13, 22], [[11, 25, 19, 15, 22, 13, 13, 22, 15, 19, 25, 11, 0, 0], [24, 10, 16, 20, 13, 22, 22, 13, 20, 16, 10, 24, 0, 0]]⟩,
  ⟨14, 35, [-11, -9, -8, -5, -4, -1, 1, 4, 6, 7, 9, 11, 17, 18], [[24, 9, 17, 18, 13, 18, 17, 13, 18, 17, 9, 24, 0, 0]]⟩,
  ⟨14, 35, [-11, -9, -7, -6, -4, -1, 1, 4, 5, 8, 9, 11, 17, 18], [[11, 26, 18, 17, 22, 18, 17, 22, 17, 18, 26, 11, 0, 0]]⟩,
  ⟨14, 35, [-11, -9, -7, -4, -2, -1, 1, 2, 3, 4, 9, 15, 16, 19], [[20, 9, 16, 20, 18, 19, 19, 18, 16, 16, 9, 20, 0, 0]]⟩,
  ⟨14, 35, [-11, -8, -6, -5, -4, -3, 1, 3, 4, 5, 11, 13, 17, 18], [[11, 22, 17, 22, 18, 14, 17, 14, 18, 17, 11, 22, 0, 0]]⟩,
  ⟨14, 35, [-11, -7, -6, -5, -4, -3, -1, 3, 4, 6, 11, 13, 16, 19], [[11, 22, 22, 16, 15, 19, 16, 19, 15, 16, 11, 22, 0, 0]]⟩,
  ⟨14, 35, [-10, -9, -8, -6, -4, -3, 3, 4, 6, 8, 9, 10, 17, 18], [[10, 26, 18, 20, 14, 17, 17, 14, 20, 18, 26, 10, 0, 0], [25, 9, 17, 15, 21, 18, 18, 21, 15, 17, 9, 25, 0, 0]]⟩,
  ⟨14, 35, [-10, -9, -8, -6, -4, -1, 1, 4, 6, 7, 8, 12, 16, 19], [[16, 16, 8, 6, 12, 7, 7, 12, 6, 0, 8, 0, 0, 16]]⟩,
  ⟨14, 36, [-18, -11, -3, -2, -1, 1, 2, 3, 4, 7, 11, 12, 13, 18], [[18, 11, 15, 13, 12, 12, 13, 15, 11, 11, 0, 0, 0, 18]]⟩,
  ⟨14, 36, [-15, -10, -4, -3, -2, -1, 1, 2, 4, 7, 10, 11, 17, 19], [[15, 26, 19, 19, 17, 16, 16, 17, 15, 19, 26, 15, 0, 0]]⟩,
  ⟨14, 36, [-14, -11, -8, -7, -2, 2, 3, 5, 7, 8, 11, 13, 14, 15], [[22, 11, 8, 15, 13, 13, 8, 8, 15, 0, 11, 0, 22, 0]]⟩,
  ⟨14, 36, [-14, -8, -7, -3, -2, -1, 1, 2, 3, 7, 8, 14, 17, 19], [[14, 28, 21, 17, 19, 20, 20, 19, 17, 21, 28, 14, 0, 0], [22, 8, 15, 19, 17, 16, 16, 17, 19, 15, 8, 22, 0, 0]]⟩,
  ⟨14, 36, [-13, -10, -5, -4, -3, -2, 2, 3, 4, 5, 10, 13, 17, 19], [[13, 26, 21, 17, 16, 19, 19, 16, 17, 21, 26, 13, 0, 0], [23, 10, 15, 19, 20, 17, 17, 20, 19, 15, 10, 23, 0, 0]]⟩,
  ⟨14, 36, [-13, -10, -5, -4, -2, -1, 1, 2, 4, 5, 10, 13, 15, 21], [[13, 26, 21, 17, 15, 16, 16, 15, 17, 21, 26, 13, 0, 0], [23, 10, 15, 19, 21, 20, 20, 21, 19, 15, 10, 23, 0, 0]]⟩,
  ⟨14, 36, [-11, -10, -7, -4, -2, -1, 1, 2, 3, 4, 10, 15, 17, 19], [[21, 10, 17, 21, 19, 20, 20, 19, 17, 17, 10, 21, 0, 0]]⟩,
  ⟨14, 37, [-16, -8, -5, -4, -3, -2, 2, 3, 4, 8, 11, 12, 14, 21], [[16, 8, 16, 12, 11, 14, 14, 11, 12, 8, 0, 0, 0, 16]]⟩,
  ⟨14, 37, [-16, -8, -5, -4, -2, -1, 1, 2, 4, 8, 10, 11, 16, 21], [[16, 8, 16, 12, 10, 11, 11, 10, 12, 8, 0, 0, 0, 16]]⟩,
  ⟨14, 37, [-14, -9, -7, -3, -2, -1, 1, 2, 3, 7, 9, 14, 17, 20], [[14, 28, 21, 17, 19, 20, 20, 19, 17, 21, 28, 14, 0, 0], [23, 9, 16, 20, 18, 17, 17, 18, 20, 16, 9, 23, 0, 0]]⟩,
  ⟨14, 37, [-14, -9, -6, -4, -3, -2, 2, 3, 4, 6, 9, 14, 18, 19], [[14, 28, 22, 18, 19, 16, 16, 19, 18, 22, 28, 14, 0, 0], [23, 9, 15, 19, 18, 21, 21, 18, 19, 15, 9, 23, 0, 0]]⟩,
  ⟨14, 37, [-13, -11, -6, -3, -2, -1, 1, 2, 3, 6, 11, 13, 17, 20], [[13, 26, 20, 17, 15, 14, 14, 15, 17, 20, 26, 13, 0, 0], [24, 11, 17, 20, 22, 23, 23, 22, 20, 17, 11, 24, 0, 0]]⟩,
  ⟨14, 37, [-13, -11, -5, -4, -2, -1, 1, 2, 4, 5, 11, 13, 16, 21], [[13, 26, 21, 17, 15, 16, 16, 15, 17, 21, 26, 13, 0, 0], [24, 11, 16, 20, 22, 21, 21, 22, 20, 16, 11, 24, 0, 0]]⟩,
  ⟨14, 37, [-12, -11, -6, -4, -3, -2, 2, 3, 4, 6, 11, 12, 15, 22], [[12, 26, 18, 22, 15, 24, 24, 15, 22, 18, 26, 12, 0, 0], [25, 11, 19, 15, 22, 13, 13, 22, 15, 19, 11, 25, 0, 0]]⟩,
  ⟨14, 37, [-12, -9, -8, -6, -4, -1, 1, 4, 6, 8, 9, 12, 18, 19], [[12, 28, 20, 18, 24, 19, 19, 24, 18, 20, 28, 12, 0, 0], [25, 9, 17, 19, 13, 18, 18, 13, 19, 17, 9, 25, 0, 0]]⟩,
  ⟨14, 37, [-11, -10, -8, -5, -4, -2, 2, 4, 5, 8, 10, 11, 15, 22], [[11, 27, 19, 22, 15, 17, 17, 15, 22, 19, 27, 11, 0, 0], [26, 10, 18, 15, 22, 20, 20, 22, 15, 18, 10, 26, 0, 0]]⟩,
  ⟨14, 38, [-19, -11, -4, -2, -1, 1, 2, 3, 4, 8, 11, 13, 14, 19], [[19, 11, 15, 13, 14, 14, 13, 11, 15, 11, 0, 0, 0, 19]]⟩,
  ⟨14, 38, [-15, -8, -7, -4, -2, -1, 1, 2, 4, 7, 11, 13, 14, 23], [[15, 15, 7, 11, 13, 14, 14, 13, 11, 7, 0, 0, 0, 15]]⟩,
  ⟨14, 39, [-14, -11, -7, -3, -2, -1, 1, 2, 3, 7, 11, 14, 19, 20], [[14, 28, 21, 17, 19, 20, 20, 19, 17, 21, 28, 14, 0, 0], [25, 11, 18, 22, 20, 19, 19, 20, 22, 18, 11, 25, 0, 0]]⟩,
  ⟨14, 39, [-14, -11, -6, -4, -2, -1, 1, 2, 4, 6, 11, 14, 17, 22], [[14, 28, 22, 18, 16, 17, 17, 16, 18, 22, 28, 14, 0, 0], [25, 11, 17, 21, 23, 22, 22, 23, 21, 17, 11, 25, 0, 0]]⟩,
  ⟨14, 39, [-12, -11, -8, -5, -4, -2, 2, 4, 5, 8, 11, 12, 17, 22], [[12, 28, 20, 17, 24, 22, 22, 24, 17, 20, 28, 12, 0, 0], [27, 11, 19, 22, 15, 17, 17, 15, 22, 19, 11, 27, 0, 0]]⟩,
  ⟨14, 43, [-16, -11, -8, -4, -2, -1, 1, 2, 4, 8, 11, 16, 21, 22], [[16, 32, 24, 20, 22, 21, 21, 22, 20, 24, 32, 16, 0, 0], [27, 11, 19, 23, 21, 22, 22, 21, 23, 19, 11, 27, 0, 0]]⟩
]

set_option maxRecDepth 8192 in
theorem table_shape : groups.all shape = true := by decide

end HeightProfileCertificate

-- TableRep
namespace TriangleHeight.Encoding

/-- One direction realizes an integral table row at a common outer scale.
Both inclusions retain the set of signed lengths as well as their base levels. -/
def TableRep (n : ℕ) (L : ℤ) (s b : Fin n → ℤ) : Prop :=
  ∃ g ∈ HeightProfileCertificate.groups, ∃ x ∈ g.bases,
    (∀ e, ∃ t ∈ g.signed.zip x, g.outer * s e = L * t.1 ∧
      g.outer * b e = L * t.2) ∧
    (∀ t ∈ g.signed.zip x, ∃ e, g.outer * s e = L * t.1 ∧
      g.outer * b e = L * t.2)

end TriangleHeight.Encoding

-- AxisCert
namespace TriangleHeight.HighClass
open TriangleHeight.Small HeightProfileCertificate

inductive Outcome where
  | reversed (i : Nat)
  | collision (i j k l : Nat)
  | row (groupIx rowIx : Nat)

structure Chart where
  g : Graph
  h : List Int
  outcome : Outcome

def arcs (m : Nat) (g : Graph) : List (Nat × Nat) :=
  (List.range m).flatMap fun i => (neighbors m g i).map fun j => (i,j)

def pairAt (h : List Int) (a : Nat × Nat) : Int × Int :=
  (zval h a.2 - zval h a.1, zval h a.1)

def tableCheck (m : Nat) (g : Graph) (h : List Int) (gi bi : Nat) : Bool :=
  match groups[gi]? with
  | none => false
  | some group =>
    match group.bases[bi]? with
    | none => false
    | some row =>
      let pairs := (arcs m g).map (pairAt h)
      let entries := group.signed.zip row
      (group.outer == zval h (m-1)) &&
        pairs.all (fun p => entries.contains p) &&
        entries.all (fun p => pairs.contains p)

def outcomeCheck (m : Nat) (g : Graph) (h : List Int) : Outcome → Bool
  | .reversed i => decide (i+1 < m ∧ zval h (i+1) ≤ zval h i)
  | .collision i j k l => decide
      (i < m ∧ j < m ∧ k < m ∧ l < m ∧ (g[i]?.getD 0).testBit j=true ∧
       (g[k]?.getD 0).testBit l=true ∧ (i,j)≠(k,l) ∧
       zval h j-zval h i = zval h l-zval h k)
  | .row gi bi => tableCheck m g h gi bi

def valid (m : Nat) (c : Chart) : Bool :=
  (zval c.h 0 == 0) && (0 < zval c.h (m-1)) && interiorChecks m c.g c.h &&
    outcomeCheck m c.g c.h c.outcome

def Certified (m : Nat) (gs : List Graph) : Prop :=
  ∀ g ∈ gs, ∃ c : Chart, c.g = g ∧ valid m c = true

theorem certified_of_charts {m : Nat} {charts : List Chart} {graphs : List Graph}
    (eq : charts.map Chart.g = graphs) (ok : charts.all (valid m) = true) :
    Certified m graphs := by
  intro g hg
  rw [← eq] at hg
  obtain ⟨c, hc, e⟩ := List.mem_map.mp hg
  exact ⟨c,e,List.all_eq_true.mp ok c hc⟩

theorem certified_append {m : Nat} {a b : List Graph}
    (ha : Certified m a) (hb : Certified m b) : Certified m (a ++ b) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (ha g) (hb g)

end TriangleHeight.HighClass

-- StrongPacked
namespace TriangleHeight.Encoding

open TriangleHeight.Small

/-- Ordered packing retaining strict order and finiteness of the endpoint labels. -/
structure StrongPacked (n : ℕ) (L : ℤ) (s b : Fin n → ℤ) extends Packed n L s b where
  strict : ∀ i j, i < j → j < m → u i < u j
  src_lt (e) : src e < m
  dst_lt (e) : dst e < m

theorem strong_pack_profile {n : ℕ} {L : ℤ} {s b : Fin n → ℤ} (hn : 2 ≤ n) (hL : 0 < L)
    (distinct : Function.Injective s) (nz : ∀e,s e≠0)
    (bounds : ∀e,0 ≤ b e ∧ b e ≤ L ∧ 0 ≤ b e+s e ∧ b e+s e ≤ L)
    (laws : Conserves L s b) : Nonempty (StrongPacked n L s b) := by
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
    unique := ?_, zero := ?_, top := ?_, base := source, side := length, edge_iff := edge, strict := ?_, src_lt := ?_, dst_lt := ?_ }⟩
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
  · intro i j hij hj
    let v : Fin X.m := ⟨i, lt_trans hij hj⟩
    let w : Fin X.m := ⟨j, hj⟩
    change X.realHeight v.val < X.realHeight w.val
    rw [X.realHeight_val, X.realHeight_val]
    exact_mod_cast X.strict (show v < w from hij)
  · exact fun e => (X.src e).isLt
  · exact fun e => (X.dst e).isLt

end TriangleHeight.Encoding

-- AxisSound
namespace TriangleHeight.HighClass
open TriangleHeight.Small TriangleHeight.Encoding HeightProfileCertificate

private theorem arc_iff (m : Nat) (g : Graph) (i j : Nat) :
    (i,j) ∈ arcs m g ↔ i < m ∧ j < m ∧ (g[i]?.getD 0).testBit j=true := by
  constructor
  · intro mem
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp mem
    cases eq
    exact ⟨List.mem_range.mp ha,List.mem_range.mp (List.mem_filter.mp hb).1,
      (List.mem_filter.mp hb).2⟩
  · rintro ⟨hi,hj,bit⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr
      ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,bit⟩,rfl⟩⟩

private theorem diff_scale {n : Nat} {L : Int} {s b : Fin n → Int}
    (P : StrongPacked n L s b) (h : List Int)
    (bot : zval h 0=0) (hc : interiorChecks P.m P.g h=true)
    (i j : Nat) (hi:i < P.m) (hj:j < P.m) :
    (zval h (P.m-1):ℝ)*(P.u j-P.u i) = (L:ℝ)*((zval h j-zval h i:Int):ℝ) := by
  rw [mul_sub,scaled_height P.toPacked h bot hc j hj, scaled_height P.toPacked h bot hc i hi,
    Int.cast_sub, mul_sub]

private theorem get_mem {α : Type} {xs : List α} {i : Nat} {x : α} (h : xs[i]?=some x) :
    x ∈ xs := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.getElem_mem hi

private theorem row_sound {n : Nat} {L : Int} {s b : Fin n → Int}
    (P : StrongPacked n L s b) (h : List Int)
    (bot : zval h 0=0) (hc : interiorChecks P.m P.g h=true)
    (gi bi : Nat) (ok : tableCheck P.m P.g h gi bi=true) : TableRep n L s b := by
  cases hG : groups[gi]? with
  | none => simp [tableCheck,hG] at ok
  | some G =>
    cases hX : G.bases[bi]? with
    | none => simp [tableCheck,hG,hX] at ok
    | some X =>
      let ps := (arcs P.m P.g).map (pairAt h)
      let ts := G.signed.zip X
      have checks : G.outer = zval h (P.m-1) ∧ (∀ p ∈ ps, p ∈ ts) ∧
          (∀ p ∈ ts, p ∈ ps) := by
        simpa only [tableCheck,hG,hX,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
          List.contains_iff_mem,and_assoc] using ok
      have coord (e : Fin n) : G.outer*s e = L*(pairAt h (P.src e,P.dst e)).1 ∧
          G.outer*b e = L*(pairAt h (P.src e,P.dst e)).2 := by
        rw [checks.1]
        have d := diff_scale P h bot hc (P.src e) (P.dst e) (P.src_lt e) (P.dst_lt e)
        rw [P.side e] at d
        have a := scaled_height P.toPacked h bot hc (P.src e) (P.src_lt e)
        rw [P.base e] at a
        constructor
        · exact_mod_cast d
        · exact_mod_cast a
      refine ⟨G,get_mem hG,X,get_mem hX,?_,?_⟩
      · intro e
        refine ⟨_,checks.2.1 _ (List.mem_map.mpr ⟨(P.src e,P.dst e),?_,rfl⟩),coord e⟩
        exact (arc_iff ..).mpr ⟨P.src_lt e,P.dst_lt e,(P.edge_iff ..).mpr ⟨e,rfl,rfl⟩⟩
      · intro p hp
        obtain ⟨⟨i,j⟩,ha,rfl⟩ := List.mem_map.mp (checks.2.2 p hp)
        obtain ⟨e,rfl,rfl⟩ := (P.edge_iff i j).mp ((arc_iff ..).mp ha).2.2
        exact ⟨e,coord e⟩

theorem realized_chart {n : Nat} {L : Int} {s b : Fin n → Int}
    (P : StrongPacked n L s b) (hL : 0 < L)
    {c : Chart} (hg : c.g=P.g) (ok : valid P.m c=true) : TableRep n L s b := by
  obtain ⟨g,h,status⟩ := c
  change g=P.g at hg
  subst g
  have checks : zval h 0=0 ∧ 0 < zval h (P.m-1) ∧ interiorChecks P.m P.g h=true ∧
      outcomeCheck P.m P.g h status=true := by simpa [valid,and_assoc] using ok
  obtain ⟨bot,hD,hc,ho⟩ := checks
  have hDr : 0 < (zval h (P.m-1):ℝ) := by exact_mod_cast hD
  cases status with
  | reversed i =>
    obtain ⟨hi,bad⟩ := of_decide_eq_true ho
    have realbad : (zval h (i+1):ℝ) ≤ (zval h i:ℝ) := by exact_mod_cast bad
    have hLr : (0:ℝ) ≤ (L:ℝ) := by exact_mod_cast (le_of_lt hL)
    have le := mul_le_mul_of_nonneg_left realbad hLr
    rw [← scaled_height P.toPacked h bot hc (i+1) hi,
      ← scaled_height P.toPacked h bot hc i (by omega)] at le
    exact False.elim ((not_lt_of_ge le) (mul_lt_mul_of_pos_left (P.strict i (i+1) (by omega) hi) hDr))
  | collision i j k l =>
    obtain ⟨hi,hj,hk,hl,e1,e2,ne,eq⟩ := of_decide_eq_true ho
    have eqd : (zval h (P.m-1):ℝ)*(P.u j-P.u i) =
        (zval h (P.m-1):ℝ)*(P.u l-P.u k) := by
      rw [diff_scale P h bot hc i j hi hj,diff_scale P h bot hc k l hk hl,eq]
    have same := P.unique i j k l e1 e2 (mul_left_cancel₀ (ne_of_gt hDr) eqd)
    exact False.elim (ne (Prod.ext same.1 same.2))
  | row gi bi => exact row_sound P h bot hc gi bi ho

theorem tableRep_of_certified {n : Nat} {L : Int} {s b : Fin n → Int}
    (P : StrongPacked n L s b) (hL : 0 < L) {gs : List Graph}
    (all : Certified P.m gs) (mem : P.g∈gs) : TableRep n L s b := by
  obtain ⟨c,hg,hc⟩ := all P.g mem
  exact realized_chart P hL hg hc

end TriangleHeight.HighClass

-- TableReflection
namespace TriangleHeight.Encoding

open HeightProfileCertificate

deriving instance DecidableEq for HeightRow

/-- Cross multiplication compares the normalized signed lengths of two rows. -/
def includedSignature (g h : HeightRow) : Bool :=
  g.signed.all fun d => h.signed.any fun e => d * h.outer == e * g.outer

/-- The two directions of inclusion separate the finitely many displayed signatures. -/
def signaturesSeparate (g h : HeightRow) : Bool :=
  decide (g = h) || !includedSignature g h || !includedSignature h g

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem separationChecked :
    groups.all (fun g => groups.all (signaturesSeparate g)) = true := by decide

/-- A pair in the first axis with no compatible same-length partners in the other two. -/
def obstructed (g : HeightRow) (x y z : List ℤ) : Bool :=
  (g.signed.zip x).any fun p =>
    (g.signed.zip y).all fun q =>
      (g.signed.zip z).all fun r =>
        !(p.1 == q.1 && p.1 == r.1 && p.1 + p.2 + q.2 + r.2 == g.outer)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem obstructionChecked : groups.all (fun g =>
    g.bases.all fun x => g.bases.all fun y => g.bases.all fun z =>
      obstructed g x y z) = true := by decide

end TriangleHeight.Encoding

-- TableBridge
namespace TriangleHeight.Encoding

open HeightProfileCertificate

private theorem base_length {g : HeightRow} (hg : g ∈ groups) {x : List ℤ}
    (hx : x ∈ g.bases) : x.length = g.signed.length := by
  have sh := List.all_eq_true.mp table_shape g hg
  simp only [shape, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at sh
  exact (sh.2 x hx).trans sh.1.2.symm

private theorem pair_above {d : ℤ} {x y : List ℤ} (h : y.length = x.length)
    (hd : d ∈ x) : ∃ b, (d,b) ∈ x.zip y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  have hy : i < y.length := h.symm ▸ hi
  refine ⟨y[i], List.mem_iff_getElem.mpr ⟨i, ?_, ?_⟩⟩
  · simpa [List.length_zip, h] using hi
  · simp [List.getElem_zip]

private theorem first_mem {p : ℤ × ℤ} {x y : List ℤ} (hp : p ∈ x.zip y) : p.1 ∈ x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  simp only [List.getElem_zip]
  exact List.getElem_mem _

private theorem signature_inclusion {n : ℕ} {L : ℤ} {s b c : Fin n → ℤ} (hL : 0 < L)
    {g h : HeightRow} {x y : List ℤ} (hg : g ∈ groups) (hx : x ∈ g.bases)
    (back : ∀ t ∈ g.signed.zip x, ∃ e, g.outer*s e=L*t.1 ∧ g.outer*b e=L*t.2)
    (forth : ∀ e, ∃ t ∈ h.signed.zip y, h.outer*s e=L*t.1 ∧ h.outer*c e=L*t.2) :
    includedSignature g h = true := by
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨v, m⟩ := pair_above (base_length hg hx) hd
  obtain ⟨e, left, _⟩ := back (d,v) m
  obtain ⟨w, mem, right, _⟩ := forth e
  apply List.any_eq_true.mpr
  refine ⟨w.1, first_mem mem, beq_iff_eq.mpr ?_⟩
  change g.outer * s e = L * d at left
  apply mul_left_cancel₀ hL.ne'
  calc
    L*(d*h.outer) = (L*d)*h.outer := by ring
    _ = (g.outer*s e)*h.outer := by rw [left]
    _ = (h.outer*s e)*g.outer := by ring
    _ = L*(w.1*g.outer) := by rw [right]; ring

private theorem group_eq {g h : HeightRow} (hg : g ∈ groups) (hh : h ∈ groups)
    (a : includedSignature g h = true) (b : includedSignature h g = true) : g = h := by
  have first := List.all_eq_true.mp separationChecked g hg
  have hh' := List.all_eq_true.mp first h hh
  simpa [signaturesSeparate, a, b] using hh'

/-- Any three represented axes with a common tile labelling violate the barycentric
identity at some tile. No assumption that the integer sides are primitive is needed. -/
theorem incompatible_table_axes {n : ℕ} {L : ℤ} {s : Fin n → ℤ}
    {b : Fin 3 → Fin n → ℤ} (pos : 0 < L) (axes : ∀ k, TableRep n L s (b k)) :
    ∃ e, b 0 e + b 1 e + b 2 e + s e ≠ L := by
  obtain ⟨g, hg, x, hx, xf, xb⟩ := axes 0
  obtain ⟨h, hh, y, hy, yf, yb⟩ := axes 1
  obtain ⟨k, hk, z, hz, zf, zb⟩ := axes 2
  have same1 := group_eq hg hh (signature_inclusion pos hg hx xb yf)
    (signature_inclusion pos hh hy yb xf)
  have same2 := group_eq hg hk (signature_inclusion pos hg hx xb zf)
    (signature_inclusion pos hk hz zb xf)
  subst h
  subst k
  have og := List.all_eq_true.mp obstructionChecked g hg
  have ox := List.all_eq_true.mp og x hx
  have oy := List.all_eq_true.mp ox y hy
  have op := List.any_eq_true.mp (List.all_eq_true.mp oy z hz)
  obtain ⟨p, hp, test⟩ := op
  obtain ⟨e, ps, px⟩ := xb p hp
  obtain ⟨q, hq, qs, qy⟩ := yf e
  obtain ⟨r, hr, rs, rz⟩ := zf e
  refine ⟨e, ?_⟩
  intro eq
  have pq : p.1 = q.1 := mul_left_cancel₀ pos.ne' (ps.symm.trans qs)
  have pr : p.1 = r.1 := mul_left_cancel₀ pos.ne' (ps.symm.trans rs)
  have t : p.1+p.2+q.2+r.2=g.outer := by
    apply mul_left_cancel₀ pos.ne'
    calc
      L*(p.1+p.2+q.2+r.2) = L*p.1+L*p.2+L*q.2+L*r.2 := by ring
      _ = g.outer * (b 0 e+b 1 e+b 2 e+s e) := by rw [←ps,←px,←qy,←rz]; ring
      _ = L*g.outer := by rw [eq]; ring
  have fail := List.all_eq_true.mp (List.all_eq_true.mp test q hq) r hr
  have eqPQ : (p.1 == q.1) = true := beq_iff_eq.mpr pq
  have eqPR : (p.1 == r.1) = true := beq_iff_eq.mpr pr
  have eqSum : (p.1+p.2+q.2+r.2 == g.outer) = true := beq_iff_eq.mpr t
  change (!(p.1 == q.1 && p.1 == r.1 && p.1+p.2+q.2+r.2 == g.outer)) = true at fail
  simp only [eqPQ, eqPR, eqSum, Bool.and_self, Bool.not_true, Bool.false_eq_true] at fail

end TriangleHeight.Encoding

namespace TriangleHeight.Compact
open TriangleHeight.Small TriangleHeight.HighEnum TriangleHeight.HighCount
open TriangleHeight.HighClass TriangleHeight.Encoding

/- One natural number per chart. The first digits are indices into the
allowed masks at each level. The next digit (base 64) gives the scale L
of the proposed chart, followed by the interior heights minus one in
base L-1. The final quotient encodes the outcome. No bound is assumed
on an actual dissection. The decoded graphs must have the required
cardinality, be distinct and satisfy every check. -/
private def digits (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | r+1, z => z % b :: digits b r (z / b)

private def readGraph : List (List Nat) → Nat → Graph
  | [], _ => []
  | row :: rest, z => row[z % row.length]?.getD 0 :: readGraph rest (z / row.length)

private def decode (m : Nat) (rows : List (List Nat)) (z : Nat) : Chart :=
  let u := z / (rows.map List.length).prod
  let L := u % 64
  let hs := (digits (L-1) (m-2) (u/64)).map fun x => Int.ofNat (x+1)
  let t := u / 64 / (L-1)^(m-2)
  let status : Outcome :=
    if t < 8 then .reversed t
    else if t < 4104 then
      let v := t-8
      .collision (v/512) (v/64%8) (v/8%8) (v%8)
    else .row ((t-4104)/8) ((t-4104)%8)
  ⟨readGraph rows z, 0 :: (hs ++ [Int.ofNat L]), status⟩

/-- Each admissible graph with this degree vector has a checked chart. -/
private def Ready (m : Nat) (ds : List Nat) : Prop :=
  ∀ g : Graph, rowsFit m 0 g → balance m g = true → degreesOf m g = ds →
    ∃ c : Chart, c.g = g ∧ valid m c = true

private def key (m : Nat) (ds ws : List Nat) := targetCode ws (targets m ds)

private def Piece (m : Nat) (ds ws : List Nat) (lo hi n : Nat) : Prop :=
  ∃ gs : List Graph, gs.length = n ∧
    Good (optionsFor m 0 ds) (maskCode ws) (key m ds ws) lo hi gs ∧ Certified m gs

private abbrev Checks (m : Nat) (ds ws : List Nat) (lo hi n : Nat) (xs : List Nat) : Prop :=
  xs.length = n ∧
  testGroup (optionsFor m 0 ds) (maskCode ws) (key m ds ws) hi lo
    ((xs.map (decode m (optionsFor m 0 ds))).map Chart.g) = true ∧
  (xs.map (decode m (optionsFor m 0 ds))).all (valid m) = true

private theorem piece {m ds ws lo hi n} (xs : List Nat) (h : Checks m ds ws lo hi n xs) :
    Piece m ds ws lo hi n := by
  refine ⟨(xs.map (decode m (optionsFor m 0 ds))).map Chart.g, ?_, good_of_test h.2.1,
    certified_of_charts (charts := xs.map (decode m (optionsFor m 0 ds))) rfl h.2.2⟩
  simpa only [List.length_map] using h.1

private theorem combine {m ds ws lo mid hi n k}
    (p : Piece m ds ws lo mid n) (q : Piece m ds ws mid hi k)
    (bounds : lo ≤ mid ∧ mid ≤ hi) : Piece m ds ws lo hi (n+k) := by
  obtain ⟨a,na,ga,ca⟩ := p
  obtain ⟨b,nb,gb,cb⟩ := q
  refine ⟨a ++ b, ?_, good_append ga gb bounds.1 bounds.2, certified_append ca cb⟩
  rw [List.length_append, na, nb]

/-- The base exceeds the number of choices. No digit carries into another.
The coefficient at the target weight counts precisely the tagged choices. -/
private abbrev Mass (m : Nat) (ds ws : List Nat) (n : Nat) : Prop :=
  ws.length = m ∧ ((optionsFor m 0 ds).map List.length).prod < 2^56 ∧
  n = product (2^56) (maskCode ws) (optionsFor m 0 ds) / (2^56)^(key m ds ws) % (2^56)

private theorem finish {m ds ws n} (p : Piece m ds ws 0 (2^56) n)
    (h : Mass m ds ws n) : Ready m ds := by
  obtain ⟨gs, len, good, cert⟩ := p
  intro g fit flow degrees
  exact cert g (from_digit h.1 rfl rfl h.2.1 good (len.trans h.2.2) fit flow degrees)

private theorem one {m ds} (ws xs : List Nat)
    (h : Checks m ds ws 0 (2^56) xs.length xs ∧ Mass m ds ws xs.length) : Ready m ds :=
  finish (piece xs h.1) h.2

private def Complete (m : Nat) (v : List (List Nat)) : Prop := ∀ ds ∈ v, Ready m ds

private theorem noneLeft {m} : Complete m [] := by
  intro ds h
  simp at h

private theorem addCase {m ds v} (hd : Ready m ds) (tail : Complete m v) :
    Complete m (ds :: v) := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | h
  · exact hd
  · exact tail w h

private def vectorList (m : Nat) :=
  ([11,12,13,14] : List Nat).flatMap fun n => degVectors m (m-1) n

private theorem listed {m v} (h : Complete m v) (eq : vectorList m = v) :
    Complete m (vectorList m) := eq.symm ▸ h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem levels2 : Complete 2 (vectorList 2) :=
  listed noneLeft (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem levels3 : Complete 3 (vectorList 3) :=
  listed noneLeft (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem levels4 : Complete 4 (vectorList 4) :=
  listed noneLeft (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_0 : Ready 5 [2,2,3,4] :=
  one [1,2,6,24,120] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_1 : Ready 5 [2,2,4,3] :=
  one [1,2,6,30,120] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_2 : Ready 5 [2,3,2,4] :=
  one [1,2,8,24,120] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_3 : Ready 5 [2,3,3,3] :=
  one [1,2,8,32,128] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_4 : Ready 5 [2,3,4,2] :=
  one [1,2,8,40,120] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_5 : Ready 5 [2,4,2,3] :=
  one [1,2,10,30,120] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_6 : Ready 5 [2,4,3,2] :=
  one [1,2,10,40,120] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_7 : Ready 5 [3,2,2,4] :=
  one [1,3,9,27,135] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_8 : Ready 5 [3,2,3,3] :=
  one [1,3,9,36,144] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_9 : Ready 5 [3,2,4,2] :=
  one [1,3,9,45,135] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_10 : Ready 5 [3,3,2,3] :=
  one [1,3,12,36,144] [
    15141640908] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_11 : Ready 5 [3,3,3,2] :=
  one [1,3,12,48,144] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_12 : Ready 5 [3,4,2,2] :=
  one [1,3,15,45,135] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_13 : Ready 5 [4,2,2,3] :=
  one [1,4,12,36,144] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_14 : Ready 5 [4,2,3,2] :=
  one [1,4,12,48,144] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_15 : Ready 5 [4,3,2,2] :=
  one [1,4,16,48,144] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_16 : Ready 5 [2,2,4,4] :=
  one [1,2,6,30,150] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_17 : Ready 5 [2,3,3,4] :=
  one [1,2,8,32,160] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_18 : Ready 5 [2,3,4,3] :=
  one [1,2,8,40,160] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_19 : Ready 5 [2,4,2,4] :=
  one [1,2,10,30,150] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_20 : Ready 5 [2,4,3,3] :=
  one [1,2,10,40,160] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_21 : Ready 5 [2,4,4,2] :=
  one [1,2,10,50,150] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_22 : Ready 5 [3,2,3,4] :=
  one [1,3,9,36,180] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_23 : Ready 5 [3,2,4,3] :=
  one [1,3,9,45,180] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_24 : Ready 5 [3,3,2,4] :=
  one [1,3,12,36,180] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_25 : Ready 5 [3,3,3,3] :=
  one [1,3,12,48,192] [
    332448] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_26 : Ready 5 [3,3,4,2] :=
  one [1,3,12,60,180] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_27 : Ready 5 [3,4,2,3] :=
  one [1,3,15,45,180] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_28 : Ready 5 [3,4,3,2] :=
  one [1,3,15,60,180] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_29 : Ready 5 [4,2,2,4] :=
  one [1,4,12,36,180] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_30 : Ready 5 [4,2,3,3] :=
  one [1,4,12,48,192] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_31 : Ready 5 [4,2,4,2] :=
  one [1,4,12,60,180] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_32 : Ready 5 [4,3,2,3] :=
  one [1,4,16,48,192] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_33 : Ready 5 [4,3,3,2] :=
  one [1,4,16,64,192] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_34 : Ready 5 [4,4,2,2] :=
  one [1,4,20,60,180] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_35 : Ready 5 [2,3,4,4] :=
  one [1,2,8,40,200] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_36 : Ready 5 [2,4,3,4] :=
  one [1,2,10,40,200] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_37 : Ready 5 [2,4,4,3] :=
  one [1,2,10,50,200] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_38 : Ready 5 [3,2,4,4] :=
  one [1,3,9,45,225] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_39 : Ready 5 [3,3,3,4] :=
  one [1,3,12,48,240] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_40 : Ready 5 [3,3,4,3] :=
  one [1,3,12,60,240] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_41 : Ready 5 [3,4,2,4] :=
  one [1,3,15,45,225] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_42 : Ready 5 [3,4,3,3] :=
  one [1,3,15,60,240] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_43 : Ready 5 [3,4,4,2] :=
  one [1,3,15,75,225] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_44 : Ready 5 [4,2,3,4] :=
  one [1,4,12,48,240] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_45 : Ready 5 [4,2,4,3] :=
  one [1,4,12,60,240] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_46 : Ready 5 [4,3,2,4] :=
  one [1,4,16,48,240] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_47 : Ready 5 [4,3,3,3] :=
  one [1,4,16,64,256] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_48 : Ready 5 [4,3,4,2] :=
  one [1,4,16,80,240] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_49 : Ready 5 [4,4,2,3] :=
  one [1,4,20,60,240] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_50 : Ready 5 [4,4,3,2] :=
  one [1,4,20,80,240] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_51 : Ready 5 [2,4,4,4] :=
  one [1,2,10,50,250] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_52 : Ready 5 [3,3,4,4] :=
  one [1,3,12,60,300] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_53 : Ready 5 [3,4,3,4] :=
  one [1,3,15,60,300] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_54 : Ready 5 [3,4,4,3] :=
  one [1,3,15,75,300] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_55 : Ready 5 [4,2,4,4] :=
  one [1,4,12,60,300] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_56 : Ready 5 [4,3,3,4] :=
  one [1,4,16,64,320] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_57 : Ready 5 [4,3,4,3] :=
  one [1,4,16,80,320] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_58 : Ready 5 [4,4,2,4] :=
  one [1,4,20,60,300] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_59 : Ready 5 [4,4,3,3] :=
  one [1,4,20,80,320] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c5_60 : Ready 5 [4,4,4,2] :=
  one [1,4,20,100,300] [] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem levels5 : Complete 5 (vectorList 5) :=
  listed (addCase c5_0 (addCase c5_1 (addCase c5_2 (addCase c5_3 (addCase c5_4 (addCase c5_5 (addCase c5_6 (addCase c5_7 (addCase c5_8 (addCase c5_9 (addCase c5_10 (addCase c5_11 (addCase c5_12 (addCase c5_13 (addCase c5_14 (addCase c5_15 (addCase c5_16 (addCase c5_17 (addCase c5_18 (addCase c5_19 (addCase c5_20 (addCase c5_21 (addCase c5_22 (addCase c5_23 (addCase c5_24 (addCase c5_25 (addCase c5_26 (addCase c5_27 (addCase c5_28 (addCase c5_29 (addCase c5_30 (addCase c5_31 (addCase c5_32 (addCase c5_33 (addCase c5_34 (addCase c5_35 (addCase c5_36 (addCase c5_37 (addCase c5_38 (addCase c5_39 (addCase c5_40 (addCase c5_41 (addCase c5_42 (addCase c5_43 (addCase c5_44 (addCase c5_45 (addCase c5_46 (addCase c5_47 (addCase c5_48 (addCase c5_49 (addCase c5_50 (addCase c5_51 (addCase c5_52 (addCase c5_53 (addCase c5_54 (addCase c5_55 (addCase c5_56 (addCase c5_57 (addCase c5_58 (addCase c5_59 (addCase c5_60 noneLeft))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_0 : Ready 6 [2,2,2,2,3] :=
  one [1,2,6,18,54,216] [
    4300731105741,932349982,24407229292462,2589406711813,
    1761417670143,365004374,18414823882214,26069738923024,
    6129853102624,365004365,6107681627165,25243217994855,
    9342498177185] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_1 : Ready 6 [2,2,2,3,2] :=
  one [1,2,6,18,72,216] [
    126116532,19375488487982,5865364040934,2501967137565,
    8939328960055] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_2 : Ready 6 [2,2,3,2,2] :=
  one [1,2,6,24,72,216] [
    1472153234520,3947450488690,2357669467561,126114242,
    12665861890682] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_3 : Ready 6 [2,3,2,2,2] :=
  one [1,2,8,24,72,216] [
    412005420,6828311817790,20774449084760,9343726853840,
    412003261,14891343413941,9996647102351,4479579921671,
    932345102,14157421723872,4479529604103,2796488006463,
    6827083136344] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_4 : Ready 6 [3,2,2,2,2] :=
  one [1,3,9,27,81,243] [
    2395213031840,4020075480,1077614769930,5454995450970,
    10079052610,7512173280610,12378640580,2528186900,
    8867580,4196314345500,1571407319761,980951096201,
    147487931,147486731,5454884491251,1725666935571,
    3505902500402,2394431143682,1571108719722,574850995722,
    9375675755283,4071706279243,2671324381723] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_5 : Ready 6 [2,2,2,2,4] :=
  one [1,2,6,18,54,270] [
    30143584142545] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_6 : Ready 6 [2,2,2,3,3] :=
  one [1,2,6,18,72,288] [
    547506615,91842886150385] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_7 : Ready 6 [2,2,2,4,2] :=
  one [1,2,6,18,90,270] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_8 : Ready 6 [2,2,3,2,3] :=
  one [1,2,6,24,72,288] [
    13377759248300,98909900738782,5389412629083,547506484,
    26167010740684,76404316198454,35194566036365] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_9 : Ready 6 [2,2,3,3,2] :=
  one [1,2,6,24,96,288] [
    189174722,189171492] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_10 : Ready 6 [2,2,4,2,2] :=
  one [1,2,6,30,90,270] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_11 : Ready 6 [2,3,2,2,3] :=
  one [1,2,8,24,72,288] [
    2972815040,95515947542360,2972815031,41381039666351,
    119678350090521,5262080232,5262075922,1398524943,
    30764774990343,29248487340193,10240716777913,29060366181923,
    2757987904,39339133397714,98474810521404,2757983585,
    51839733961875] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_12 : Ready 6 [2,3,2,3,2] :=
  one [1,2,8,24,96,288] [
    53844325376120,618008221,29252283686351,70954163834481,
    91850133789802,10241454151143,21234438869465] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_13 : Ready 6 [2,3,3,2,2] :=
  one [1,2,8,32,96,288] [
    618004800,98917148384820] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_14 : Ready 6 [2,4,2,2,2] :=
  one [1,2,10,30,90,270] [
    17486237947960] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_15 : Ready 6 [3,2,2,2,3] :=
  one [1,3,9,27,81,324] [
    1118706100,1118704900,1818753260,28174287020300,
    3945547202731,15157098222331,53463074531,15155588640131,
    32422946661,8467024821,59761501,8914337950141,
    13797468563362,862276499122,13951836122,7446666541562,
    25854844873532,19971290743812,16490488822,12277702225982,
    46764482610563,27889761723,1695440523,14796400735053,
    88792807813,1695437653,189555338990053,52820548103,
    59757183,238714950555663,35886646279263] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_16 : Ready 6 [3,2,2,3,2] :=
  one [1,3,9,27,108,324] [
    11271904486410,75322697410,27210736580,13303740,
    566842811,11270487802611,10259722265522,3592144383402,
    1094926092,15158390488132,12665515741243,1094923933,
    58582706470613,47296510850453,25529218865813] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_17 : Ready 6 [3,2,3,2,2] :=
  one [1,3,9,36,108,324] [
    7450647855880,18187298016920,23540393191760,42930833880,
    18181699293000,25861932163490,45563494340,3592807935841,
    221232251,10258600860722,30920370421323,23462795191683] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_18 : Ready 6 [3,3,2,2,2] :=
  one [1,3,12,36,108,324] [
    36129321633360,73332589860,3286863900,59907835810,
    13299190,57013516587310,221229721,44739640960621,
    19496359463461] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_19 : Ready 6 [4,2,2,2,2] :=
  one [1,4,12,36,108,324] [
    4599114714000,3419097517560,1752683616020] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_20 : Ready 6 [2,2,2,2,5] :=
  one [1,2,6,18,54,324] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_21 : Ready 6 [2,2,2,3,4] :=
  one [1,2,6,18,72,360] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_22 : Ready 6 [2,2,2,4,3] :=
  one [1,2,6,18,90,360] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_23 : Ready 6 [2,2,2,5,2] :=
  one [1,2,6,18,108,324] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_24 : Ready 6 [2,2,3,2,4] :=
  one [1,2,6,24,72,360] [
    84034078411824] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_25 : Ready 6 [2,2,3,3,3] :=
  one [1,2,6,24,96,384] [
    2097787462,821259854,821259845] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_26 : Ready 6 [2,2,3,4,2] :=
  one [1,2,6,24,120,360] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_27 : Ready 6 [2,2,4,2,3] :=
  one [1,2,6,30,90,360] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_28 : Ready 6 [2,2,4,3,2] :=
  one [1,2,6,30,120,360] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_29 : Ready 6 [2,2,5,2,2] :=
  one [1,2,6,36,108,324] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_30 : Ready 6 [2,3,2,2,4] :=
  one [1,2,8,24,72,360] [
    101679166381163,5782940484,5782940475] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_31 : Ready 6 [2,3,2,3,3] :=
  one [1,2,8,24,96,384] [
    4459222641,7893120442,220678326760763,273952393285764,
    4136981945,161244486296715,336335447854885] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_32 : Ready 6 [2,3,2,4,2] :=
  one [1,2,8,24,120,360] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_33 : Ready 6 [2,3,3,2,3] :=
  one [1,2,8,32,96,384] [
    4459222450,237665762672230,362235975092480,295040569356551,
    7893113772,237658079977743,4136975284] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_34 : Ready 6 [2,3,3,3,2] :=
  one [1,2,8,32,128,384] [
    927012240,927007381,2097776522] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_35 : Ready 6 [2,3,4,2,2] :=
  one [1,2,8,40,120,360] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_36 : Ready 6 [2,4,2,2,3] :=
  one [1,2,10,30,90,360] [
    6106421160,6106418281,57019289492443] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_37 : Ready 6 [2,4,2,3,2] :=
  one [1,2,10,30,120,360] [
    57024892635641] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_38 : Ready 6 [2,4,3,2,2] :=
  one [1,2,10,40,120,360] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_39 : Ready 6 [2,5,2,2,2] :=
  one [1,2,12,36,108,324] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_40 : Ready 6 [3,2,2,2,4] :=
  one [1,3,9,27,81,405] [
    2126740902,30084420393262,2126740663,3616046063,
    5710294463,125536113868943] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_41 : Ready 6 [3,2,2,3,3] :=
  one [1,3,9,27,108,432] [
    62126773198412,274671814692,194125738822,89642462,
    171257862855453,13384813813,567450913333,2543160853,
    131984065943,89642223,89640303,328256880474063] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_42 : Ready 6 [3,2,2,4,2] :=
  one [1,3,9,27,135,405] [
    41478134259653] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_43 : Ready 6 [3,2,3,2,3] :=
  one [1,3,9,36,108,432] [
    1678059420,67699890038260,125410303929740,70211417788521,
    56554762823361,218829753481,35303582681401,77129683102131,
    3882750608971,77118336354371,132267736821,56554463397642,
    86191176592162,44989938115322,6010479869443,146574042813403,
    971257406831003,326552463483,2543156403,146560805771883,
    973114717909733,194474097383] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_44 : Ready 6 [3,2,3,3,2] :=
  one [1,3,9,36,144,432] [
    86224719980600,233909801400,62141853242970,360775989850,
    96181008333483,1642389133] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_45 : Ready 6 [3,2,4,2,2] :=
  one [1,3,9,45,135,405] [
    124740127600] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_46 : Ready 6 [3,3,2,2,3] :=
  one [1,3,12,36,108,432] [
    1678056970,218862099550,20182083670,132552228020,
    2728123400,20182079360,1368710436802520,112367179079041,
    326569886101,8189184781,167131598771,89640071,
    133434709575551,8071414941,89635761,351962059185801,
    147098966324481,240400313856482,218845506422,8189180462,
    209444916335942,336161565012,89635752,163819794952512,
    67099495716792,12848155743,199120672613233] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_47 : Ready 6 [3,3,2,3,2] :=
  one [1,3,12,36,144,432] [
    286083248940,19955230,147050008940,19952000,
    19949120,392150676638240,107500307998741,1642385882,
    133451144928782,107495470698542,51836534807822,163839003124743] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_48 : Ready 6 [3,3,3,2,2] :=
  one [1,3,12,48,144,432] [
    195827985735720,969442660124700,377884887670,178825868650,
    331847821,331845121] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_49 : Ready 6 [3,4,2,2,2] :=
  one [1,3,15,45,135,405] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_50 : Ready 6 [4,2,2,2,3] :=
  one [1,4,12,36,108,432] [
    2709545800,18848083775920,25156152780,2709544365,
    7576919259285,31556891472765,69623552945,1575146890,
    60284620210,14581620250,88495950] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_51 : Ready 6 [4,2,2,3,2] :=
  one [1,4,12,36,144,432] [
    15000462017640,1716428885,1716427925,961908725,
    16475631007825] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_52 : Ready 6 [4,2,3,2,2] :=
  one [1,4,12,48,144,432] [
    14999183573040,9090708088680] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_53 : Ready 6 [4,3,2,2,2] :=
  one [1,4,16,48,144,432] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_54 : Ready 6 [5,2,2,2,2] :=
  one [1,5,15,45,135,405] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_55 : Ready 6 [2,2,2,3,5] :=
  one [1,2,6,18,72,432] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_56 : Ready 6 [2,2,2,4,4] :=
  one [1,2,6,18,90,450] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_57 : Ready 6 [2,2,2,5,3] :=
  one [1,2,6,18,108,432] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_58 : Ready 6 [2,2,3,2,5] :=
  one [1,2,6,24,72,432] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_59 : Ready 6 [2,2,3,3,4] :=
  one [1,2,6,24,96,480] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_60 : Ready 6 [2,2,3,4,3] :=
  one [1,2,6,24,120,480] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_61 : Ready 6 [2,2,3,5,2] :=
  one [1,2,6,24,144,432] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_62 : Ready 6 [2,2,4,2,4] :=
  one [1,2,6,30,90,450] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_63 : Ready 6 [2,2,4,3,3] :=
  one [1,2,6,30,120,480] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_64 : Ready 6 [2,2,4,4,2] :=
  one [1,2,6,30,150,450] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_65 : Ready 6 [2,2,5,2,3] :=
  one [1,2,6,36,108,432] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_66 : Ready 6 [2,2,5,3,2] :=
  one [1,2,6,36,144,432] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_67 : Ready 6 [2,3,2,2,5] :=
  one [1,2,8,24,72,432] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_68 : Ready 6 [2,3,2,3,4] :=
  one [1,2,8,24,96,480] [
    8674410805] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_69 : Ready 6 [2,3,2,4,3] :=
  one [1,2,8,24,120,480] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_70 : Ready 6 [2,3,2,5,2] :=
  one [1,2,8,24,144,432] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_71 : Ready 6 [2,3,3,2,4] :=
  one [1,2,8,32,96,480] [
    241483665353233,8674410614] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_72 : Ready 6 [2,3,3,3,3] :=
  one [1,2,8,32,128,512] [
    6688833860,6688833851,11839680552,11839670842,
    3146681163,6205472824,6205463105] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_73 : Ready 6 [2,3,3,4,2] :=
  one [1,2,8,32,160,480] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_74 : Ready 6 [2,3,4,2,3] :=
  one [1,2,8,40,120,480] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_75 : Ready 6 [2,3,4,3,2] :=
  one [1,2,8,40,160,480] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_76 : Ready 6 [2,3,5,2,2] :=
  one [1,2,8,48,144,432] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_77 : Ready 6 [2,4,2,2,4] :=
  one [1,2,10,30,90,450] [
    6314865483] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_78 : Ready 6 [2,4,2,3,3] :=
  one [1,2,10,30,120,480] [
    9159631801,163847384621803] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_79 : Ready 6 [2,4,2,4,2] :=
  one [1,2,10,30,150,450] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_80 : Ready 6 [2,4,3,2,3] :=
  one [1,2,10,40,120,480] [
    9159627360] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_81 : Ready 6 [2,4,3,3,2] :=
  one [1,2,10,40,160,480] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_82 : Ready 6 [2,4,4,2,2] :=
  one [1,2,10,50,150,450] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_83 : Ready 6 [2,5,2,2,3] :=
  one [1,2,12,36,108,432] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_84 : Ready 6 [2,5,2,3,2] :=
  one [1,2,12,36,144,432] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_85 : Ready 6 [2,5,3,2,2] :=
  one [1,2,12,48,144,432] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_86 : Ready 6 [3,2,2,2,5] :=
  one [1,3,9,27,81,486] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_87 : Ready 6 [3,2,2,3,4] :=
  one [1,3,9,27,108,540] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_88 : Ready 6 [3,2,2,4,3] :=
  one [1,3,9,27,135,540] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_89 : Ready 6 [3,2,2,5,2] :=
  one [1,3,9,27,162,486] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_90 : Ready 6 [3,2,3,2,4] :=
  one [1,3,9,36,108,540] [
    68785406304581,100703291554941,3190111263,459732670575263] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_91 : Ready 6 [3,2,3,3,3] :=
  one [1,3,9,36,144,576] [
    514127242007740,1697328422780,248429491084531,1671860467571,
    429467603428522,882139783082,4973434882735043,87940005603,
    1621942276803,3814741203,45892044991853,1068795797850813,
    2825604940093,3814734733,93540009263] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_92 : Ready 6 [3,2,3,4,2] :=
  one [1,3,9,36,180,540] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_93 : Ready 6 [3,2,4,2,3] :=
  one [1,3,9,45,135,540] [
    387915320801,2084500752403] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_94 : Ready 6 [3,2,4,3,2] :=
  one [1,3,9,45,180,540] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_95 : Ready 6 [3,2,5,2,2] :=
  one [1,3,9,54,162,486] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_96 : Ready 6 [3,3,2,2,4] :=
  one [1,3,12,36,108,540] [
    129882198021,5424069081,19355920401,574716477963081,
    3190110972,217725423312,19355920392,238201037326272,
    646910809494682,27014422873,27014420723] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_97 : Ready 6 [3,3,2,3,3] :=
  one [1,3,12,36,144,576] [
    1037845237820,4092194720,2902286259920,30273125600,
    534520231941,134463321,134460441,960530582182761,
    113467637424362,881511481982,88167684062,12283777262,
    52584708252,134463312,134460432,509550711357312,
    961520991862,134453962,1117039680686602,1621070120343,
    134460073,134453603,1291938145793363] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_98 : Ready 6 [3,3,2,4,2] :=
  one [1,3,12,36,180,540] [
    11086280,91025354806262] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_99 : Ready 6 [3,3,3,2,3] :=
  one [1,3,12,48,144,576] [
    2517088570,2517085870,4982705941278190,1696422664270,
    30273118930,1833548709985030,1756712248280,630717464332321,
    1503915542466901,43866808798981,156281743621,12283770601,
    1391355119474461,1013286766511,535205764451,52812383421,
    5010205490319302,962460333012,1197730211234283,1680071991673] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_100 : Ready 6 [3,3,3,3,2] :=
  one [1,3,12,48,192,576] [
    1589994654389160,4955240983616940,1795315969260,3014674957260,
    7395443820,1136673845110,1867869238340,1275396301,
    2463583682,2463578823] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_101 : Ready 6 [3,3,4,2,2] :=
  one [1,3,12,60,180,540] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_102 : Ready 6 [3,4,2,2,3] :=
  one [1,3,15,45,135,540] [
    38064781800,266633265110681] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_103 : Ready 6 [3,4,2,3,2] :=
  one [1,3,15,45,180,540] [
    13299160] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_104 : Ready 6 [3,4,3,2,2] :=
  one [1,3,15,60,180,540] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_105 : Ready 6 [3,5,2,2,2] :=
  one [1,3,18,54,162,486] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_106 : Ready 6 [4,2,2,2,4] :=
  one [1,4,12,36,108,540] [
    58999010,2435084810,2435084210,4261695910] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_107 : Ready 6 [4,2,2,3,3] :=
  one [1,4,12,36,144,576] [
    163101637845,4064318805,82794234399045,453392818385,
    2362723570,96722797810,162586573090,132746190] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_108 : Ready 6 [4,2,2,4,2] :=
  one [1,4,12,36,180,540] [
    1580109005] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_109 : Ready 6 [4,2,3,2,3] :=
  one [1,4,12,48,144,576] [
    43095073631420,63091746492500,4064316520,123071217492100,
    123064208723200,278450629620,157228429684345,221908132810] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_110 : Ready 6 [4,2,3,3,2] :=
  one [1,4,12,48,192,576] [
    43105009907520,2574643505] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_111 : Ready 6 [4,2,4,2,2] :=
  one [1,4,12,60,180,540] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_112 : Ready 6 [4,3,2,2,3] :=
  one [1,4,16,48,144,576] [
    209039918084880,383420420730,304180298105,132742835] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_113 : Ready 6 [4,3,2,3,2] :=
  one [1,4,16,48,192,576] [
    2574641700,143269095876510] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_114 : Ready 6 [4,3,3,2,2] :=
  one [1,4,16,64,192,576] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_115 : Ready 6 [4,4,2,2,2] :=
  one [1,4,20,60,180,540] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_116 : Ready 6 [5,2,2,2,3] :=
  one [1,5,15,45,135,540] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_117 : Ready 6 [5,2,2,3,2] :=
  one [1,5,15,45,180,540] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_118 : Ready 6 [5,2,3,2,2] :=
  one [1,5,15,60,180,540] [] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c6_119 : Ready 6 [5,3,2,2,2] :=
  one [1,5,20,60,180,540] [] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem levels6 : Complete 6 (vectorList 6) :=
  listed (addCase c6_0 (addCase c6_1 (addCase c6_2 (addCase c6_3 (addCase c6_4 (addCase c6_5 (addCase c6_6 (addCase c6_7 (addCase c6_8 (addCase c6_9 (addCase c6_10 (addCase c6_11 (addCase c6_12 (addCase c6_13 (addCase c6_14 (addCase c6_15 (addCase c6_16 (addCase c6_17 (addCase c6_18 (addCase c6_19 (addCase c6_20 (addCase c6_21 (addCase c6_22 (addCase c6_23 (addCase c6_24 (addCase c6_25 (addCase c6_26 (addCase c6_27 (addCase c6_28 (addCase c6_29 (addCase c6_30 (addCase c6_31 (addCase c6_32 (addCase c6_33 (addCase c6_34 (addCase c6_35 (addCase c6_36 (addCase c6_37 (addCase c6_38 (addCase c6_39 (addCase c6_40 (addCase c6_41 (addCase c6_42 (addCase c6_43 (addCase c6_44 (addCase c6_45 (addCase c6_46 (addCase c6_47 (addCase c6_48 (addCase c6_49 (addCase c6_50 (addCase c6_51 (addCase c6_52 (addCase c6_53 (addCase c6_54 (addCase c6_55 (addCase c6_56 (addCase c6_57 (addCase c6_58 (addCase c6_59 (addCase c6_60 (addCase c6_61 (addCase c6_62 (addCase c6_63 (addCase c6_64 (addCase c6_65 (addCase c6_66 (addCase c6_67 (addCase c6_68 (addCase c6_69 (addCase c6_70 (addCase c6_71 (addCase c6_72 (addCase c6_73 (addCase c6_74 (addCase c6_75 (addCase c6_76 (addCase c6_77 (addCase c6_78 (addCase c6_79 (addCase c6_80 (addCase c6_81 (addCase c6_82 (addCase c6_83 (addCase c6_84 (addCase c6_85 (addCase c6_86 (addCase c6_87 (addCase c6_88 (addCase c6_89 (addCase c6_90 (addCase c6_91 (addCase c6_92 (addCase c6_93 (addCase c6_94 (addCase c6_95 (addCase c6_96 (addCase c6_97 (addCase c6_98 (addCase c6_99 (addCase c6_100 (addCase c6_101 (addCase c6_102 (addCase c6_103 (addCase c6_104 (addCase c6_105 (addCase c6_106 (addCase c6_107 (addCase c6_108 (addCase c6_109 (addCase c6_110 (addCase c6_111 (addCase c6_112 (addCase c6_113 (addCase c6_114 (addCase c6_115 (addCase c6_116 (addCase c6_117 (addCase c6_118 (addCase c6_119 noneLeft)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_0b0 : Piece 7 [2,2,2,2,2,2] [1,2,6,18,54,162,486] 0 37405039274064 96 :=
  piece [
    2456026807224240,987016502278590,1732092653280105,5783719697213055,
    2675864902539405,381403982422320,1874357801139270,898542750216226,
    530577909550576,170534346841,5307846786401191,170534346706,
    170534303656,11274546584769856,11275452775654006,3992391814712206,
    1874337576664921,6258939410229871,2895702831968071,3800668790711627,
    3959915013977,2235154759170242,54844401421442,9948334000592,
    9498131792,30010984970298107,8400958165307,7573877626247057,
    107848884455025257,28434547506257,141630538263326657,72033204885407,
    9637805407607,9498088607,32972399478421007,41440554578704322,
    12563675945819522,651955533272,651955495472,183351751197760472,
    16912018007268872,294430756440078,1446894768821028,898389303771378,
    170534346693,170534303643,7492983103977843,7493683151373993,
    2455401561440193,170534303508,5782575885585708,2895676787589723,
    1163656532911923,47733305807479,8213737737532429,9325092746779,
    12020929559394094,13057586605294,3599550920879044,23435253051585244,
    40293424650244,107663051478086644,28383675405394,3806316463594,
    9498088594,23878237269948994,40381419169510909,1849503962841109,
    5331117522109,24492523202198509,107639828015253124,32958806187199324,
    17738540977672324,3761873476188724,3800332024242080,5177519101280,
    1527212360663030,11596741778409230,13031348610230,16011680766614630,
    39489130725380,6189795463580,9498088580,8212637678820980,
    5561250576219845,96465258599045,846251769245,20498589962195,
    9498045395,183389236038127595,107873388421227710,12744873814910,
    846251769110,141598005179713925,24493369023669125,12562572970207325] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_0b1 : Piece 7 [2,2,2,2,2,2] [1,2,6,18,54,162,486] 37405039274064 72057594037927936 38 :=
  piece [
    28077305806281,294366170667231,323349126736896,1589139692205846,
    986709319088046,1075167574485711,634859419351911,500465186901682,
    116192162632,3599528857816297,2335901016059497,116192157247,
    116192119447,31017205148680447,7824387569460847,31017251818509112,
    16904539375375312,5812333842304312,2335778134404712,1527195481600283,
    901764682019483,116192157233,116192119433,8213087055664433,
    2459224947804833,116192114048,42843663760053248,16368659079391448,
    42843720396985913,8672542625325113,5812047187759313,3799704621957084,
    2459202884743284,1527043417552284,500344862676684,12019211125513899,
    5812021129557099,3761630602327299] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_0 : Ready 7 [2,2,2,2,2,2] :=
  finish (combine c7_0b0 c7_0b1 (by decide)) (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_1b0 : Piece 7 [2,2,2,2,2,3] [1,2,6,18,54,162,648] 0 39656004790346 96 :=
  piece [
    30536267571192405,24406451775048270,12517960492774620,3477956803006,
    53245820961581206,1769945874871,43975943672189071,74475667187969221,
    17673352250475421,4464354930407,4464354892607,3334380733607,
    508877673976258007,63830265788994272,407473229814844472,528018113629472,
    298174585780833872,386093741152622,78985837082822,233241515822,
    118833696091472222,9662966523624378,3477956802993,37288868308349193,
    68808932527195608,1769945874723,24402586335772923,57623405552299473,
    24402586778009823,2440797383779,2440797378394,2440797340594,
    6079025773594,407459981335569994,7338945403009,613473238381296409,
    396928851113058124,10088524068268324,107877333565324,88271671596369724,
    613262244798234874,376255193122704274,137929714937224,155717811854974624,
    2440797378380,2440797340580,3334380733580,97725830215857980,
    2440797335195,10078862322395,15988982140595,7338945397610,
    3334380560810,15988982011010,891393849034234010,629332857798550925,
    190028666226125,5895138844325,115019802739957475,802447572752675,
    5895138714875,581321674904217875,583030832915825,233241343025,
    867426255546953225,201239942823896225,4470501506952231,2893344598486581,
    809564514846,20691734564381046,28018819518449196,7326935605515396,
    809564514711,16328159380588911,40629332901115461,16328159795177811,
    12515591197408926,3747825087915126,12515672869433676,32025166394951632,
    38715390693982,16595768878386247,84457769231740447,250225136461447,
    195766434616065847,102733810672597,18024760154797,73103867797,
    65942866223600197,190703857886034112,6264081069052312,37447010605312,
    66328113760161712,396915575870394862,314654854690272262,75120370073212] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_1b1 : Piece 7 [2,2,2,2,2,3] [1,2,6,18,54,162,648] 39656004790346 72057594037927936 66 :=
  piece [
    118830622988494612,322789990874800327,118781273161082527,88271330696603527,
    11624146492207927,4260312521077,65942866251118477,7599465673602233,
    43363080713164433,103890602557433,43360779514785833,137920204192583,
    27233258762783,73103867783,23190590884928183,24038509757111048,
    507662743602248,3219143788448,77045528085398,73103824598,
    407310400817162798,322784357180038913,74688646242113,3219143788313,
    63826400321941463,315720898640663,3219143658863,525944889631977863,
    372523494323813,73103695013,650668724676329213,155714008568360213,
    407316863592501128,115668788253472328,48982993374698528,4260312515678,
    970901574195822878,194781137227817078,89290541453000078,32023119972930084,
    1000689725596284,24864322429284,16424131145361684,75616551235242834,
    57703501365456234,53774731241184,32021429269870584,143023847823574899,
    104011866642099,3219143788299,33940033337317449,405437525504649,
    3219143658849,421267710017337849,174519742115799,73103694999,
    526122490596665199,118827549885560199,396908495742901314,53519733296514,
    3219143658714,149478229767129714,650888459948819529,149482421231694729,
    66325516451608929,25122939989431929] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_1 : Ready 7 [2,2,2,2,2,3] :=
  finish (combine c7_1b0 c7_1b1 (by decide)) (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_2 : Ready 7 [2,2,2,2,3,2] :=
  one [1,2,6,18,54,216,648] [
    341068695856,53253027716918206,24406210684454071,150734903417655257,
    427751479954457,193136357173607,18996272807,4645781077472,
    324130632607808672,341068695843,37294673558918193,341068695708,
    341068609458,68817780440207808,12517797148357923,33045923173247673,
    84466656045447244,541279283266444,80669849125594,18996272794,
    532042382980599109,149093894098309,194799296987280859,338769985676059,
    385477522415209,18996186409,323988131000389324,66335041851344524,
    7615453103074,404798607554970274,32028797351463230,195832340866430,
    146798557573580,18996272780,10355065847645,18996261995,
    146504548295510,313715774030746460,3447405633260,811619796725660,
    1692503540660,245829574712810,18996175610,18996100010,
    747209250176515010,149500581599445725,7615453016675,723266924970655475,
    500783237417715875,194790217411554875,4910698917734046,3463214170549911,
    11564988786287661,586417477447,65946248541728647,89258060029909312,
    17345874905360512,2424650831062,111208641010986262,586417477433,
    23193190322288633,115022192937333848,35475382349925713,2424650744663,
    188330946140287463,145725773450883863,86427003256530863,16426086605509284,
    4918773764528484,1215409823034,32024811588042234,25124900841141699,
    1215409736649,150723093795535449,118833013213395849,63826279527714849,
    201155182848056514,48984563725759314,35473982669763714,25123920415170714] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_3 : Ready 7 [2,2,2,3,2,2] :=
  one [1,2,6,18,72,216,648] [
    10616918296270890,28026323379080640,22552958166488505,2894234476990876,
    9664109934200626,341068692091,341068605841,63151278050370241,
    341068605706,53245820436114106,16429762296526277,1000948538456027,
    143046896910563492,334114062553292,84469881405837242,63469482558333242,
    4470033038177642,677355578771042,529385269424811842,82722906667592,
    115687783037757107,424869685319661107,529403997544193507,198905968930907,
    240756253333323707,656440067784534857,392570423285207,88283604141451322,
    1303911077072,4471126572824478,341068605693,37288867810530093,
    32029030921687879,46874242785837094,182563478369853094,230361119945633494,
    261434796754894,190790304722331694,182558076945990844,185729402597194,
    240769179381750709,190801034413636924,16428531379917080,57715281072429080,
    75624156702353480,109567980994880,57706573942923680,97739311380630830,
    241405314197180,1464788860066295,355914949609206695,527709672332495,
    1692503536895,63467021056892045,230360798758816445,484207950234395,
    143895655646795,4671832748971910,371986311787264310,371995485449034125,
    240762394921886525,11123065807723297,232384325047,88274384832820912,
    4919252157883283,232384325033,24040622368448498,232384314248,
    232384238648,149491478135946113,115672570472078513,16425100345972884,
    63461961279354099,46866512349566499] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_4 : Ready 7 [2,2,3,2,2,2] :=
  one [1,2,6,24,72,216,648] [
    9665254146768225,2894235112892850,9664110735990600,1847360245440,
    20697412385314065,48871840010971815,20695600445824215,1847360159055,
    68818245507139455,40638381953323680,16331159077840080,24406331450827470,
    12517960492575870,852529477426,13645173130354051,33951306589483801,
    13643773450192201,63155702836277416,3477956600656,53249424601733281,
    33046067468069071,32030843773476227,195842321786627,150032378240852,
    18996263252,7643349930602,109950491439002,18996177002,
    97730487272425802,2568420340217,18996090617,787286302131711017,
    341507939577751457,329469170733857,10106510082257,611330662132082,
    18996090482,400596754371230882,1303910979872,597781849967178272,
    160993535007710672,852529391028,25509019621171428,18840053779915653,
    6670798467184053,3477956600643,37291771182293268,57715443338541829,
    196587338352978229,111508234692229,157394212532045029,385771282410454,
    107496510254854,18996176854,43363233495769654,143037806220343444,
    534508785549844,10106510082244,241393674292069,18996090469,
    323807231214830869,75627760895623430,253838729853830,5895110994230,
    309665074660055,18996090455,157393904754494855,4470449749771431,
    2893344598287831,10613405949461046,232384314232,232384238632,
    57712038293792632,16425275357641432,232384227847,160992836536362247,
    71431276731086647,232384227833,75623567827578233,32023241209118633] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_5b0 : Piece 7 [2,3,2,2,2,2] [1,2,8,24,72,216,648] 0 19898753622596 96 :=
  piece [
    37657157002799250,19901036395950,1118854042798965,114912747279512865,
    80918570453565,128421212543796180,80687266922580,39383788758046080,
    267278984405922480,265438282452480,924794942194349280,315592612410780,
    42146866719180,82531713180,201253912335337980,18362831715019395,
    2570245205295,94657232304512610,48990603514391010,2570245194510,
    2570245118910,741848157298064910,89297901986521710,591722981177322225,
    201169850830910625,88280550005024625,25126371465673425,8936005134180451,
    199076723066851,84776461857151,82531799551,48476065276884166,
    39157924106566,19313358204526066,146656327109106466,111621536196466,
    185050380635981266,399663987690766,59773351887166,82531713166,
    93290641569337966,54381122987383681,534803236750081,6099208530481,
    250951173172381,82531626781,1390431758665215181,48476057314256596,
    25925765610598996,2570245194496,2570245118896,185063026306016896,
    37651487171881696,2570245108111,926564523238122511,194795106739166911,
    740416788902211826,115680198112890226,66332876985038626,3461810329652,
    2554292374352,3461810329367,3461810243267,285907832203948067,
    7615729567967,141002817672767,10383017804882,97991730845825282,
    812019337879682,2554292201582,592602598045982,233241220382,
    109249971287253797,12382991695697,4464382296497,12382991609312,
    4464382285712,974225956582900112,784696721359433027,652908102664861427,
    149496390742995827,35799684708900153,56951209658553,13333047973054053,
    88912846300818453,151547432820453,146645316431261253,189732888282753,
    28944172143153,82531713153,71191357423753953,64510086342957768,
    3413879465826168,26740598532168,64504281589900968,267271904278423383] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_5b1 : Piece 7 [2,3,2,2,2,2] [1,2,8,24,72,216,648] 19898753622596 72057594037927936 66 :=
  piece [
    109810066797783,6099208530183,84531258334938198,48471294614318598,
    35797752473024598,8494505170537398,204576948597219813,88277476902090213,
    48986858841374613,3461810329354,3461810243254,185043273717580054,
    4441959919954,77053103400754,3461810242969,5497751140539769,
    10383017804584,412934361893536984,193101768823384,175937019670495399,
    64504101933192199,398853878724329014,258145898278717414,115676394826275814,
    6076537244855,37649433644321255,521232990007655,2554292201555,
    379308617533955,233241220355,6076537244570,175923771191104970,
    105944599831370,219720763534649000,139418064230797400,64503940690035800,
    8495022022496556,5498115458470956,593578218456,593578142856,
    50983411635056856,19311152253385656,35795812191690171,25922859612110571,
    12675134174384571,5497751140537371,94648012995795786,35475582300090186,
    25125145940414586,18360380664501757,2424650815657,1226468856457,
    64503760480543372,35794000252200172,160285268975656987,124024601594413387,
    48984805313811787,2424650729258,1226468845658,114893667283924058,
    84523451590264973,64500858103933373,25921266644835773,48466098946840959,
    35791946724637359,18358180546995759] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_5 : Ready 7 [2,3,2,2,2,2] :=
  finish (combine c7_5b0 c7_5b1 (by decide)) (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_6b0 : Piece 7 [3,2,2,2,2,2] [1,3,9,27,81,243,729] 0 28609081516360 96 :=
  piece [
    37436407743400,54634142700,54634141200,12498300500,
    8129912220,8129905820,54634135520,216238774410720,
    54634134020,24858790637135620,168839093320,157242716296520,
    8129912040,8129905640,20355576464695340,210679722540,
    8129854640,3049061612240,8129848240,3049061555440,
    26568939933940,256975282795540,222291824721140,139949686986073940,
    73875586192028440,7709280569706040,15031199034326040,27084053095857240,
    4888943899740,12498185340,256199516814940,58528573108439740,
    60885325397660,35704463260,47021770036960,885832160,
    33172683740260,57123298793860,161991279253860,16658882865060,
    91934895643560,52486765481160,885774760,38405461991063560,
    12559944375327201,6441861007838501,93128308901801,154922885101,
    154922883601,48440930901,8129912021,8129905621,
    42100216074391321,36341217738521,8129854621,24855027633644221,
    8129848221,67787486988851421,154922877921,154922827521,
    99118306545121,84645594434329921,154922876421,154922826021,
    32573219813174021,776686144401221,816724411721,52486691753321,
    123313901358921,32563611506327721,8129854441,153364144748041,
    8129848041,57122948531241,45869036623965741,114132634829995341,
    72623696941,58528572721369741,77925599036061,1751485385661,
    97249141661,97249040861,152927435419361,56884420072961,
    885774561,11778235789847361,22629764492888002,71756536849602,
    201293699575302,210679722502,12557297245150602,201249444236202,
    130440744472202,95334238022771402,154922877902,154922827502] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_6b1 : Piece 7 [3,2,2,2,2,2] [1,3,9,27,81,243,729] 28609081516360 41820383094850 96 :=
  piece [
    1166121393102,29642685904537902,154922876402,154922826002,
    61716250264214002,38313398519793202,91934858779702,12498185302,
    52350184398902,16997835078743702,29787685022,29787678622,
    29787628222,154922820322,273534572855522,3794045778722,
    154922818822,42094023290908422,156275257364138022,395036770122,
    95500455381322,128429387447632522,29787684842,29787678442,
    29787628042,58539310098756142,210679607342,3794045778542,
    187552795522462,223637596062,16549986601662,123449764161762,
    885716962,38405328561808162,4035726384803,21351162567696103,
    36333439433703,4035726327403,779466721906603,10950782740886703,
    367056945903,71676320720303,83144340271321103,387623695573203,
    367056944403,48440916503,48440815703,91504877070103,
    65223535702903,29787677823,29787627423,29787621023,
    274108248454301123,367056938723,126350314966723,42304906566737923,
    342366702109923,628810526027523,26463877467623,367056937223,
    160700268172098823,2944680890923,1539738216523,52335696788523,
    187811635407723,305741009723723,141098697323,29787677643,
    29787627243,29787620843,65046909750748943,177407541455402543,
    533912581270543,758969087006033743,507066397743,91314123851343,
    349020010203263,98553440232863,97249026463,241355232410563,
    98679515112163,885716163,1121522269048719363,885659363,
    200432567999240963,2980259098524804,1928837564028104,12556079848419404,
    25751923106704,247507157624,247507151224,18678907446580924,
    7074678053320124,4883962359932224,3272997246761824,32570676934453824] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_6b2 : Piece 7 [3,2,2,2,2,2] [1,3,9,27,81,243,729] 41820383094850 61594294886980 96 :=
  piece [
    13791827207025024,68387351803524,91712863721124,53720987873646724,
    9986645371415524,75383383868044,30751714217644,11267264629644,
    7429390064844,29492827344,29492776944,27083604497934544,
    5320907904983344,12557206983701605,9093578162927205,4446490378420905,
    1928518635112105,22625769246236205,17000902698185805,1197401890069805,
    392315685489005,12013631323505,18108282953105,22625554255374705,
    4444917796823505,7074020546914625,53717573511484225,42087961724905825,
    51278142369925,67786469542485125,18672670352464325,148224750178445,
    21785559676045,30590968681645,29492769745,35488940586740945,
    10882373939728145,42723644540494406,15462118015725706,10950724403655306,
    122596893340309006,58899832663760206,49914174420306,35778746959506,
    2809979885906,766017814706,24943549045659426,18063661017673026,
    122592584473122626,247517233754726,116206042824326,2809979828326,
    766017807526,616649609030747526,222634401626313126,92492574747246,
    119530604808846,15841866018446,29492762546,29492712146,
    927145189185236146,222634572343503346,99654481840091346,44215279078472946,
    29647209154364007,16999266710729607,17000715613429607,6438869180720807,
    12554710848475307,9091707775624907,2979396480846507,706893062999307,
    926026402427,926026396027,926026345627,67782329328225727,
    13791590964116927,4882868991952127,92335076505972808,42717839787440008,
    38470582117908108,21347448427375308,21348580889549708,7558741596118508,
    926026395228,926026344828,926026338428,617823978382490528,
    494651452951368128,95348758880276128,42304804711503328,44216722322555328,
    23647388889608928,493702150853499209,394549417716264809,99592542173154409] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_6b3 : Piece 7 [3,2,2,2,2,2] [1,3,9,27,81,243,729] 61594294886980 72057594037927936 6 :=
  piece [
    50410626828026509,38468647200168109,28906796192948109,15459256447503309,
    10949257658651309,7558701101000909] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_6 : Ready 7 [3,2,2,2,2,2] :=
  finish (combine (combine (combine c7_6b0 c7_6b1 (by decide)) c7_6b2 (by decide)) c7_6b3 (by decide)) (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_7 : Ready 7 [2,2,2,2,2,4] :=
  one [1,2,6,18,54,162,810] [
    119933539394664423,18080885639824,867426760178429224,18080885634425,
    24916798333625,36718485767825,1256460849436166825,87815442466488411,
    74466586451208276,33041304768502626,11532898775812,752377030449485212,
    915058197267239677,469898094810605077,227680321798027,201239942824155427,
    11532898770413,9771665437613,24339148631813,1076510539518038813,
    194781137228034278,1689350403709478,9799341047678,712945780478198678,
    853021903648628,551774555828,1256460220831318028,256835590521397028,
    7031748647784,157380642313277184,7031748642399,15952182733599,
    24339148631799,891380709184166799,1291178980596101214,1325455267575426129,
    315954303229329,9799341047529,240735898627046529,867400480505381079,
    324091155493731429] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_8 : Ready 7 [2,2,2,2,3,3] :=
  one [1,2,6,18,54,216,864] [
    6955913608008,3539891751873,553026990519878223,79729270215409,
    2439031492162609,2095278190394631274,4996419406786474,3561406866373624,
    466483040824,79729270129010,6668761463810,4124779212812210,
    31977964283210,2958341970281328875,109327173047675,9124851726572075,
    11790277691075,2567851654319225,466483030025,466482954425,
    4220369957423577425,1619129031861,276794122497062211,148932242823686076,
    969386992242567262,1975530078946462,1704023733829612,146207744812,
    36057593605477,2164677948728576677,1446430751102448863,31822803863663,
    4043716382732063,6438287579063,1164467703599213,146207734013,
    146207658413,2579779406858169413,36057593519078,4084918257781365878,
    2579817120057354278,783552918383481278,249454553242983234,1028277579970434,
    1391294606053584,146207744784,872951360961168849,49728700151649,
    4811082476396049,6438287579049,584944110863199,146207733999,
    146207658399,2164609972526169399,5485706805281328714,640312381943514,
    1275231949771914,6438287578914,1746808378478669664,3412687166376864,
    6438287319864,2039982766156014,146207399214,3056294088059414214,
    3054993589287790929,1110049547494965729,601329355539402129,298964842463577129,
    52765059339879,3056337333512807079,969349504263638079] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_9 : Ready 7 [2,2,2,2,4,2] :=
  one [1,2,6,18,54,270,810] [
    883209529509860,16621736210,916713397808402075,210319375231292063,
    170440625352002049,58038615410899914,265393159719274464] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_10b0 : Piece 7 [2,2,2,3,2,3] [1,2,6,18,72,216,864] 0 44122368255064 96 :=
  piece [
    126321182061071190,87964178705230920,51022945269743176,6955913604391,
    254033846584280791,419984059396501606,3539891748121,190095580220696521,
    370617961682485471,195479111633422577,1062169911545411792,460722242324600192,
    109327891897592,2288399366769762392,8928709869407,1579854785684725007,
    3231069906041375207,3841240806632387522,2288468556774583922,3518429265145322,
    743955140361954122,3842585944316877272,56049660826740872,2288399366824799072,
    2569108864267622,314259400769077593,239867077572469323,4881594765394,
    711812320398900994,2727266688044735194,1608027130780941124,3231114644431476724,
    912396559513918924,4881594765380,393143055743700980,725686655741087180,
    4881594754595,4881594678995,1833566974035722195,109327891551995,
    31977964020395,4461459352999986395,14677890803810,50250291881410325,
    2270372698248054725,11538517737215977925,4903752655455725,11790277428125,
    1607888749333170125,11558619026171891675,3562949624434025,13341595441774881,
    1619129028096,97721258600024496,203390247427957446,175630883771413311,
    115425079878478282,872996359518947497,711812317744951897,1604097445753297,
    481498936420386097,711811489576845247,22243855687092847,1579803272981663047,
    744430106827597,912417189014253112,2288398063111092712,743935996831198912,
    743953481482123327,314786573422787483,249455601820951883,810337297753283,
    151233521669634083,393142321855533233,9836899791444833,393111432182399033,
    936091628587583,1538448710573229098,2832449483074898,6438287575298,
    286056986481154448,872974690343574848,575349063822026048,6632450326815848,
    6438287316248,2727185674925586248,1731273768512798,596772312341198,
    23248188751618313,1340600115204438713,3971393671301737913,1930531520895713,
    6438287316113,1340541424195410113,4678938685173203663,2071628279890013] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_10b1 : Piece 7 [2,2,2,3,2,3] [1,2,6,18,72,216,864] 44122368255064 72057594037927936 16 :=
  piece [
    1607955379963136528,912394690509460928,8520625041878,195450682688013084,
    393110698293972684,195442346317918884,14396422654882299,711773201243958699,
    1833484609095433899,2360153683167699,6438287316099,1110001028019186099,
    1538414635795379649,1126976904753999,2270233695550067514,1607886145113009729] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_10 : Ready 7 [2,2,2,3,2,3] :=
  finish (combine c7_10b0 c7_10b1 (by decide)) (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_11 : Ready 7 [2,2,2,3,3,2] :=
  one [1,2,6,18,72,288,864] [
    682137390241,682137390106,682137217456,711886532110157642,
    5085997157251442,3391000671715373507,2042130018979307,1446561137300832857,
    3621648870422657,682137390093,682137217443,682137217308,
    1538657672277197494,2490539881987294,873062959458816844,4324467224438644,
    4006604598782688709,1679872485014509,486432346120013480,1068371437699280,
    314826667280352830,1659929927318630,111451368813695,22246148923084445,
    1538553192199028045,4281215301473045,9272637806505845,3385007079845,
    57756684842795,1916518878267436310,11478367990364083910,52126113280910,
    3517168792425710,3385007079710,55813705551071660,215009996542010,
    2270551859057546525,15230906205875,1172834954648,601375716645866513,
    4849301661863,286064413729226499,2430819645849,1110073727937885714] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_12 : Ready 7 [2,2,2,4,2,2] :=
  one [1,2,6,18,90,270,810] [
    289693005077492,363776953683845642,1275784016285507,626080922165494,
    197927749325480,363766843132796495,1220563011413495] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_13b0 : Piece 7 [2,2,3,2,2,3] [1,2,6,24,72,216,864] 0 37457115751500 96 :=
  piece [
    114996562311696600,21441753157815,314297689102138215,21441753157680,
    276827882750938080,511007765820663030,12606502117470,239894219227257870,
    239893603672258095,66092423526294495,148951799967923445,12606446821801,
    185178973982842201,33758993231416,33758993231281,33758992972231,
    20827414511071,299588860756939696,553028001219816646,772187371716602,
    1783871987193002,6668761467002,1252826845958083802,483276220846217,
    20157724644617,107355372825017,8928709774082,1290768356292482,
    107355372824882,1758603097323032,6668761121432,107355372565832,
    13570359998675539832,2280853985041581872,4903804080996272,49929147992672,
    3655566609258497,466482944897,1731674373440597297,79881831527447,
    466482685847,4446733784123602247,1494394242163696247,12606446821653,
    114977936351674053,231255990358743003,33758993231268,33758992972218,
    33758992972083,20827414251873,370617166747176498,4881594756454,
    4881594680854,1055476521146854,725712936879523654,2993154037525804,
    1484222933412384604,4881594670069,2412792157668469,107355372824869,
    936794938059019,12158051201419,107355372565819,11518273012426483819,
    14677890794884,658962671777284,107355372565684,3494842327969843684,
    3220363560931946674,3518474165153074,49929147733474,2530959624722803474,
    6616613222375299,466482685699,2063767364949682099,647598988397008099,
    4881594670055,1604165127972455,73436916152855,1166061555243005,
    6668761121405,73436915893805,2049405721280563805,149764695753020,
    149764695752885,73436971016675,2444961742764389300,3539836453431,
    67890661225209831,67890320823106056,19323646225782456,51013133215379406,
    12198362255046,126292779712939671,254016968364744621,12198361995861] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_13b1 : Piece 7 [2,2,3,2,2,3] [1,2,6,24,72,216,864] 37457115751500 72057594037927936 58 :=
  piece [
    221628048133992486,148932708415656276,249466358220132232,725737118871032632,
    821654564186632,393127610907523432,1414657166048857,464184668597257,
    146207735257,115413149932192057,919915502290207,314774856089373007,
    575365211968461847,2863008098628247,31977964280647,936061049802472,
    146207648872,982573162283573272,23059051079422,146207389822,
    2718151311982258222,1001493091126576222,1901560231661642662,1290736560833062,
    31977964021462,2136316061167123462,4110676743623287,146207389687,
    1443717644734450087,518532149220976087,8520625031077,3376147445057821477,
    647598285087345877,321968909647791877,314787164702829833,1565843562276233,
    19598626712633,1165230733098458,146207648858,486339823138517258,
    36153752999408,146207389808,1051163755838290208,393111434781136208,
    3220226154076517423,48678296744663,1731603879776933288,801155221792037078,
    486338992315946634,1028306831201034,19598626453434,725660377533427434,
    2428076581799259,146207389659,596450662285618059,195442348584880059,
    48678296744649,1443687127922501274] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_13 : Ready 7 [2,2,3,2,2,3] :=
  finish (combine c7_13b0 c7_13b1 (by decide)) (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_14 : Ready 7 [2,2,3,2,3,2] :=
  one [1,2,6,24,72,288,864] [
    203443297138828215,3694720495455,175674977520940080,342494519154335430,
    87963497900811870,146768168006956201,420027262161234631,1240212219723002,
    37992545402,37992523817,2018801963663057,37992523682,
    1834373989553432,37992351032,37992199832,4220429809758277832,
    2445232025908075472,1705058959428,88980503979628053,185191311847391403,
    314296095194610618,6955913205858,276826477347474483,148950868783218273,
    22682946847278229,52230291140629,38446989002854,37992545254,
    2566549378078204,37992372604,3586493498543044,37992523669,
    783881590577419,37992351019,37992199819,3600915763627237819,
    212355564076628659,1094951118786259,111614712875059,20213020169059,
    81842682929284,37992350884,37992199684,2063806474704421684,
    15230906033074,2880819754085918674,2063923804300999474,647629936628197474,
    1640854189871030,37992523655,1502859925841405,37992351005,
    37992199805,1484266180413829805,37992178220,2437047415957460,
    37992178085,3376383114066129875,13341333781035831,61062144857682261,
    1172834954632,151254341885537032,518569159055467447,4849301489062,
    801208664159870662,647627826532999462,321977291360197462,249475524803851433,
    982613662400817863,2430819473034,314798295732158634,249464770782151434,
    115412467081477434,801189520629201849] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_15 : Ready 7 [2,2,3,3,2,2] :=
  one [1,2,6,24,96,288,864] [
    115005874157873025,3694720315440,468986519721156240,1705058779426,
    231272166484644226,6955913198641,486472132808538227,15201432993306227,
    1252985982426851027,78184188261827,1484269265930647427,811636422806852,
    82006027498202,460761691375748642,48081594760237442,293281760825042,
    20213020161842,1260117397313267,3114579021684617,38551166333417,
    2280923174880279857,11498623721048000657,6918841030740482,2638298702717282,
    2607822132272,2607821981072,1051337337502765429,1782822413674054,
    873041290283511844,2172374197852736644,3072674109300469,1202720093693269,
    486414735505047830,1252944032614112630,3653970545364455,1481257105757255,
    1062168861971627045,2603006860135670,464768649832,464768628247,
    464768477047,464768628233,464768477033,464768455448] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_16 : Ready 7 [2,2,4,2,2,2] :=
  one [1,2,6,30,90,270,810] [
    50310792798458100,22322539402057950,89000775376930515,64206368618536501,
    658272337551452,16621579052,459914984132658902] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_17b0 : Piece 7 [2,3,2,2,2,3] [1,2,8,24,72,216,864] 0 19950427449418 96 :=
  piece [
    24846881711565,24846881700780,24846881625180,33685449627180,
    3243442154792899980,571853951469455295,483299666443995,256827613390500510,
    1232358277096952910,2986163847578910,1878813731751331710,1483093209825210,
    288151841525610,1189534391610,648236591974432410,2210329395143076225,
    67382704092536625,516064867994625,601379996611459425,3743154273124981725,
    2652005704557408525,772215572338425,1001550521828829225,24846881700766,
    24846881625166,20772118587166,1081209541134595966,24846881614381,
    51084447396781,109643078937181,135701444320068496,701323126387352896,
    1643182206842896,571816493903587696,1811162609217196,379486899797596,
    1189534391596,307744038808768396,331905426278830111,4951631416164511,
    32868561656911,1223492257578811,1189534305211,3841197564717845611,
    3242305176854541826,833997405444226,32868561656626,627432783042410926,
    3519688133537326,32868561397726,5741134392498547726,3657162617447626,
    1189534046026,8120596715432146426,1228319062386832426,466483033967,
    54607522242767,466482947582,54607522231982,107203695886382,
    51075821305697,1235892366275682497,79730154934397,758645325855197,
    109479734627312,534517286162455712,6755897872846112,37309107872012,
    2535120901204412,2456089962812,109479734627027,4525485811062391427,
    1292114150253827,109479734368127,969388588969428527,11216935311347442527,
    4905297183242927,79730154588827,6618918346641227,1166094953775227,
    2456089703627,15292284996753,15292284921153,33685449627153,
    895269578753443953,37412621749968,1296800196957024768,37412621739183,
    33685449281583,109643078677983,5034965506625587983,543654761770884198,
    16989010341560598,392349743930598,218473422557539398,1030428392294485698] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_17b1 : Piece 7 [2,3,2,2,2,3] [1,2,8,24,72,216,864] 19950427449418 37491341273158 96 :=
  piece [
    701279060949312498,608627442706398,388325607341853198,1785036819352749813,
    1056654325860213,32868561656613,423596573449226913,4207141222145313,
    32868561397713,4827816881333779713,2133792208967613,1189534046013,
    6801953008407922413,1001531378298160413,3743106444241514628,659847628961028,
    32868561397428,1110079868668915428,466483033954,36161771106754,
    77605073951569,466482688384,77605073940784,77605073778784,
    75026399403184,51075821305399,25348820644290199,1744944076827167299,
    1146951423451999,109479734627014,2520299662009111414,1605694172877814,
    109479734368114,667545087857268514,3480056846596146514,5797858176362914,
    54476691708814,4112433939825214,745075078767214,2456089703614,
    109479734367829,5168552428736724229,177879378269586229,1043084078858629,
    466482947555,36161771095955,107203695886355,466482688370,
    77605073940770,77605073778770,49833596235170,77605073767985,
    107203695454385,75016335875000,1174949375466583400,1029513832461800,
    75016335616100,370073005278996500,2055780969034962500,3449194470218900,
    79730154588800,4844133726417200,936825682383200,2456089703600,
    825831235753255715,9050959681246115,3518159919460415,2456089530815,
    11377650424018663430,1586550641949830,54533118095652456,293290070779160856,
    833458490714856,370087191025699656,608601785697156,113548083413556,
    466483031556,186573676566016356,278836152792420171,10995502281560571,
    155375913242571,169048124116483371,701278126391701671,571797350372832471,
    364273753426371,307732747088829171,1012857261009549786,500851721796186,
    20213075864586,256812400244042886,1976431569281286,20213075605686,
    2810863183884979686,1438093214087586,466482685986,3349973089040050386] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_17b2 : Piece 7 [2,3,2,2,2,3] [1,2,8,24,72,216,864] 37491341273158 52866922457158 96 :=
  piece [
    809551496155600386,351847515674816601,169047703866965001,169047324591767001,
    25348820644287801,14677946098101,135689493361052901,797670268032810216,
    381579536592128616,176543002845845016,14677946087316,3349970295596797716,
    783569799201394116,402489198710704116,2810860623016871031,601346236357309431,
    298974621118545831,132656228570511831,20151642169657,571777377347298457,
    22985507734357,269713224351157,20151642169372,16987759490658172,
    1235821872612191272,731504832283972,49824970402987,1488179510956279387,
    811413965997787,49824970144087,423573990009780487,2520208488194418487,
    2864096600042887,22985507388787,2913537806001187,455360642991187,
    1103548679587,811145180958261802,218463621839198602,23065852411702,
    1724058495007903417,978274726507059817,481497705420810217,77441729628517,
    23065852400917,23065852238917,4677354015335783317,4431886578202908232,
    3351065322174128632,1493736200188910632,743934404416967032,31897066307258,
    135683005702807658,2334884793742058,14617065439958,1146918135508358,
    1103548938758,31897066306973,666672261014071373,485638575597773,
    31897066048073,229778952855636473,1472816688360978473,1566608084426873,
    36058256796773,3471825687057173,586044003087173,1103548679573,
    534490145668711688,4766294485342088,2464627237540388,1103548506788,
    979585119947071403,543597299384019803,278813570624682203,77441729628503,
    23065852400903,23065852238903,1744894705185287303,23065852228118,
    5483853253500954518,3971395167832419833,912372262506618233,31897066306959,
    543578187648727359,631908606285759,31897066048059,177795287432436459,
    1030306325047122459,1931431573802859,22985507388759,2011724961777159,
    349060607055159,1103548679559,31897066047774,811093669637268174] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_17b3 : Piece 7 [2,3,2,2,2,3] [1,2,8,24,72,216,864] 52866922457158 72057594037927936 10 :=
  piece [
    36714400242546174,373911126410574,2520160659310951389,1015943585373789,
    1400226087231228204,811093632312464604,439378223987150604,351820403216135004,
    1723989260157603819,743915260886298219] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_17 : Ready 7 [2,3,2,2,2,3] :=
  finish (combine (combine (combine c7_17b0 c7_17b1 (by decide)) c7_17b2 (by decide)) c7_17b3 (by decide)) (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_18b0 : Piece 7 [2,3,2,2,3,2] [1,2,8,24,72,288,864] 0 26478777608772 96 :=
  piece [
    825944500209486480,3659414987972880,811665784971180,165063617580,
    15845300234910,1228405462442657310,1493890846125578625,299010941854145025,
    38559295006125,1804911263490228525,370139621531790466,1680670185284866,
    1260185356107166,165063617566,52230401711281,165063595981,
    15845300234896,571870735353665296,2095381414921387711,601409539439563426,
    38559294833326,2958524220035774926,2164818936054631726,969426078385477726,
    6923620675667,1220337620800367,1660730447662082,5108584746782,
    57766195744097,57766195722512,5547351030710826227,116359995421727,
    116359995270527,56186886180527,3056522670442874927,293322894927150453,
    2065530069668853,641402709291153,165063617553,811275604481550168,
    678006780356568,462251768558401668,1371591975736068,2192566825150368,
    165063444768,1355446428622983,1488300447897620883,34494429858483,
    5954461867403283,12198417065283,1000099402385583,165063423183,
    165063271983,4220549514760261983,439473178610666598,129019832339200998,
    24765983422098,701342962444788498,481550752753771413,24765983249313,
    2497222788073310913,1804880746678279713,783601450742245713,2578844913802961028,
    744009383249534628,481537799333671428,298992781486021428,6923620675654,
    783320944768354,6923620675369,6923620502869,1780881689939569,
    4283964010509784,1354712539937284,20766035626084,2520344451713416084,
    9277118220030484,8883919837984,490752295014784,2532604822212784,
    466482459184,811248278248959799,81853631699299,2434482432138090214,
    81853631677714,81853631526514,37308443844514,2579938639818266914,
    11197129470744637429,4218748271945958229,3055178926217604229,601377887898074629,
    1068372820078055,5108584746755,2463250974189770,667762532609270] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_18b1 : Piece 7 [2,3,2,2,3,2] [1,2,8,24,72,288,864] 26478777608772 72057594037927936 58 :=
  piece [
    12153074506070,1235889892000456070,4903750941054470,15231459133970,
    998724577926770,3607741098372770,466482459170,2437982084244485,
    109327172456885,5108584401185,466482437585,1400464936423434200,
    81853631677700,81853631526500,37308443844500,1235923881677498900,
    81853631504915,4085097815117861315,13454602399525616630,1110128386595813030,
    2585703914856,135700419961601256,129013325714186571,36720772996480971,
    8883422206071,229805494935828471,132664888035211386,8883422033286,
    783599340647198886,648234124721959686,389580434823109686,8838079648057,
    218480385264063772,23794487987272,644796037972938187,23794487965687,
    23794487814487,14616512004487,1001528187774266887,8838079626458,
    351858618613866173,23794487965673,23794487814473,14616512004473,
    462186356763098873,23794487792888,1446455010839525288,218470606608810159,
    14555078461659,14555078310459,8475282084459,370071154798202859,
    543613252335229374,439407765432966174,351832711773828174,96932214869402574,
    1190226860020880589,298973224175524989] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_18 : Ready 7 [2,3,2,2,3,2] :=
  finish (combine c7_18b0 c7_18b1 (by decide)) (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_19b0 : Piece 7 [2,3,2,3,2,2] [1,2,8,24,96,288,864] 0 37439399143504 96 :=
  piece [
    218519497451996550,11567233780432050,543712955336367765,601443238536186180,
    2837717493081114180,3231299981361730980,1699815097989780,1608064983491287380,
    3381931294736269680,1836431498602380,299020673950166610,5140490410110,
    1110182889762153825,439490087242726951,1355415849938551,370153753751706451,
    229825051029786451,17870863650179251,2516819637574051,1235928913613527651,
    653230910775151,278881268467002166,666806359509498166,979709444487202966,
    866795895909766,666741559509175366,1236032049777709666,2224212338890366,
    15049194036068581,6789443287938445381,2985033541624981,12198417057781,
    783633775014712081,5730566996781632881,5201319455124781,1527193151837581,
    169077708748406596,5140490410096,601426359100385011,5140490388511,
    5140490237311,1916523023863668226,1340722184054813026,6923620657352,
    6923620484852,38622304506774452,6923620484567,1659040402663830167,
    601409538057166982,20766035607782,11277380694337280582,4950086887788182,
    2709315286943586482,11297481983293204082,81854350527182,3609283856784782,
    1110207147951595412,24765983390912,8928764592512,3135241227157886627,
    1608062379270864227,129026280958746153,543692249749146153,666763123511650953,
    1096130084805753,543637212091735353,701344690334221653,1222694557354353,
    543673838835373368,23250690453015783,1608062377612160583,351874628132841798,
    1110155599306068213,743991768542717013,6923620484554,1174985834496726154,
    744009381811842184,2270419032480147784,1916481120499550614,912439690504368214,
    218490185982382955,12153074487755,1658991030966656555,3483182432940155,
    853269560124738455,1744988815051156055,81854350527155,2533862032080755,
    351873449222082170,1174984532386515770,1110128385047701385,50250291880830185,
    1175052510082046600,543635553211728200,2270462279537169815,1608025873625786615] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_19b1 : Piece 7 [2,3,2,3,2,2] [1,2,8,24,96,288,864] 37439399143504 72057594037927936 16 :=
  piece [
    25351959024182556,1187156458056,169054889029065771,481524173017044186,
    381590777107420986,743971029722750587,481511219596944187,96941706317707358,
    4849301630858,2452937712458,439424615672606573,278824811139888173,
    912415390511409788,743952683836730588,218462201616638559,128995551035664159] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_19 : Ready 7 [2,3,2,3,2,2] :=
  finish (combine c7_19b0 c7_19b1 (by decide)) (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_20 : Ready 7 [2,3,3,2,2,2] :=
  one [1,2,8,32,96,288,864] [
    423641176917288450,2065567449749250,825823551617700,165063598500,
    38655454741200,501437804670000,165063426000,1494473081265171600,
    1294287226329595665,8135677544851716465,878113162344465,2531144961653146065,
    3748235074260915,1000801495709715,165063425715,647647520756211315,
    1488332054593550880,3015592157179680,76858798116480,2674804403048130,
    165063252930,2445147079694717730,5140490388495,5140490237295,
    1731846831268865295,321996848670674895,5140490215710,2445235114852884510,
    801231795914045310,25730677256401,165063253201,4446913341460542001,
    1574676673547438866,1661561214427666,51179998404466,3195638920904116,
    165063252916,2063888884710941716,5140490215696,2063965707665076496,
    647646817446365296,5108584402802,79881831291602,466482440402,
    111603930137267,3220409895164290067,3483227333294867,3150991824562517,
    6768879716091317,466482440117,24765983218097,8928764570897,
    3376327002394663697,825906978887150853,2491591003291653,51179998404453,
    1504657156424103,165063252903,1731744867103421703,111603930137254,
    1785001529057986054,4950138313070854,1807121024146504,3562898143611304,
    466482440104,1187156263656,647644707351156456,321987070015421256,
    4849301458057,2452937690857,1195484860832743657] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_21 : Ready 7 [2,4,2,2,2,2] :=
  one [1,2,10,30,90,270,810] [
    10690214905350,10690214819250,617981429969260050,12383295823950,
    241649832936750,175950589917237765,19279647487665,7646169864465,
    405625149879967380,175937636497224180,862099741167016995,595154871072253395,
    240769208080179795,16839075068851,114903445939169251,1220001797623651,
    7922926409551,1302807282013951,594766900351,19279647401266,
    7646169853666,617980193661268066,489853593596920981,333381113249869381,
    139423722891651781,25537910358452,18654553683152,28093443074867,
    587526906925394582,16839075068553,405599394219520953,329923814359353,
    333380663251096968,219721115217133368,109240902742995768,25537910358154,
    405598870179314569,139417795381720956,109236234599389356,48468705268419756,
    175923449423666557] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_22b0 : Piece 7 [3,2,2,2,2,3] [1,3,9,27,81,243,972] 0 28729607988297 96 :=
  piece [
    228265334245976440,147733918188966040,253143219410040,340583543357037240,
    496662308311740,776290568741340,1571517828810940,696464256853811740,
    113827896536260,699387621029860,482815748689860,306729137517060,
    5677430935560,24033087269160,440861130760,533871169135283560,
    14865010518060,3503302755660,14865010511660,3503302698860,
    1137262857941360,183428529314960,49900925896560,247002068879793360,
    190693448641119601,303248548190901,49709840940248421,1553372289126021,
    1069397412434021,9766965813549221,1136637791959721,24033013541321,
    684772369866921,452662464336563721,228240850946425241,493312941285952441,
    1617880650360541,820525501532358941,482327374424061,21575623013661,
    114030943441661,3502970924861,447496663361,447496612961,
    7806437514561,247002067995059361,985167671929061,458333296960261,
    50095493880361,636249531745350761,5688932854861,5688932798061,
    477766632694161,302924374932292561,5958931902296402,284519479742118002,
    33152429906002,12877855036269202,5677394071702,183666670757302,
    7806400650902,190643507063219702,84176249364766822,2251626926872422,
    69935735654022,776799218206122,1042899569169322,68520084268522,
    493311293870706042,420961198187642,69935735481242,961706549422797242,
    751807269233342,1067891517796542,68520084095742,1121597663497427742,
    1354016839582462,288242984344062,5651700325662,447496605762,
    12992060048962,31618334380162,287868298481862,1354978989803462,
    5651700153062,938172965325062,9372015089162,440860900362,
    31618334207562,888034963507283562,30275859183662,30275859177262,
    30275859126862,8846150538862,1619471331950962,23911435874162] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_22b1 : Piece 7 [3,2,2,2,2,3] [1,3,9,27,81,243,972] 28729607988297 41854760659017 96 :=
  piece [
    1409375668084605362,368545849691409362,48782508433203,1213366848804716403,
    9335114448503,478193960299703,9301936842103,22440046258903,
    13024832151623,257335906567525223,3145609377630823,35089412438923,
    2251674261348523,9301936784523,22440046251723,2203074679511723,
    95719671141323,13024831978843,1213365886727864443,859339561013708443,
    667836826802043,9335114218143,1572533359159743,2250680112715743,
    35014652067743,67842192574943,67842192466943,3142658709162943,
    31554596344543,12168959343855002143,30282568599263,982738924260863,
    185310363870463,447496598563,447496548163,69733979024163,
    4787710949728299363,20626853015363,1504705293860963,30282568426663,
    185030197304263,1832897231564263,983519261233863,50095493865963,
    14779079671563,50095493707563,440860899563,964218436906366763,
    10432789183054738763,440860842763,5780195630968363,4422477363777241963,
    30275859176463,30275859126063,8846150538063,30275859119663,
    50088784615763,3069664967477363,302924955593363,726409441363,
    5409662370812563,1067309288720563,49900925608563,2912003318163,
    1719719778390935763,402498888735404,734114270704,734114269204,
    281276316504,59575640224,84176543539493824,59575633824,
    209454663072237024,734114263524,734114213124,1042853526090724,
    209429694052787524,734114262024,734114211624,209453092629071624,
    2630405696106824,3079476821324,302923333922924,1099057376968524,
    84164453621937324,59575640044,458332375589644,59575633644,
    185605239020844,228239767108183344,493311206134564944,1014133194544,
    147707208414515344,14100119161044,14100119104244,2250677901048344] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_22b2 : Piece 7 [3,2,2,2,2,3] [1,3,9,27,81,243,972] 41854760659017 48417470489172 96 :=
  piece [
    411243800571846744,54159911951350844,147715825374398044,281276086144,
    184465643079364544,456760236629664,5688564387264,447275471264,
    447275370464,662928572116964,287779898786564,11946760164,
    32526474532784964,288636323062664,106052357053864,725241301365964,
    126685221593668364,76626190958936205,784631371301805,1043340020305805,
    284485137940077005,734114263505,734114213105,12987562698705,
    76614705647795505,734114262005,734114211605,412100912755535605,
    123397938574698805,303528714581305,96881954905,477034218952505,
    45239954238513305,166813534625,166813528225,166813477825,
    734114205925,2203012711185125,12656192044325,734114204425,
    256871974935638025,639161130313571625,1633448923725,910824778830925,
    377389729177706125,166813534445,166813528045,166813477645,
    279912527010909745,2140771280945,12656192044145,166813361845,
    166813355445,166813305045,28859138637045,175698738161145,
    3142587930340345,12656191871545,587830655562707545,696491989972719645,
    147715022439657245,21764747879670845,228215327160522845,23263329902945,
    1614671491682145,696432338859645345,228203119573137345,935685382940065,
    912241621665,105597160547265,552481004635365,11946702565,
    126684863165161765,431768177007465,1830366886761065,8792218614665,
    173189443530665,478568719598765,11946529965,368545175891325165,
    159857105794065165,32312778577006,2809103603756206,76937319652560306,
    1532036011506,667014391241906,262052230694770706,2248652888014806,
    1532036010006,281276302106,281276201306,724244130375706,
    222564974192506,166813527426,166813477026,166813470626] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_22b3 : Piece 7 [3,2,2,2,2,3] [1,3,9,27,81,243,972] 48417470489172 55014523675722 96 :=
  piece [
    1672906732959638726,1532036004326,1017839348240326,147546744028779526,
    2612999669015526,2588725683429126,175256075413226,1532036002826,
    859337075421916426,23130103572526,5405300770126,476979807630126,
    581390157673326,2185981507413326,678375714926,166813527246,
    166813476846,166813470446,354797007938966546,817961732054628146,
    4299474992144146,1813517535871659346,4100756951346,402646388900946,
    166813354646,166813304246,28859138636246,166813297846,
    14729571369946,291140935735546,3067283184331546,97452057891546,
    418234241041534746,5443098705599122746,4299511561002746,1504030461304346,
    5452955693292121946,14729571368446,1675424505600822046,159779564543946046,
    397583503419695646,281276071746,48672064181346,281275913346,
    69442975009346,2990012701436546,460529394704546,4099297943464546,
    678375542146,1203053399670551746,1354944706452866,551972281378466,
    447275356066,983375786772166,457207912929766,11946701766,
    2560581086201640966,11946644966,739964300135970566,41713763624266,
    287832614069866,432809511113866,1354912634543466,69691880743566,
    726282635573166,477765010505166,11946529166,32983224380366,
    32983224272366,11946472366,10450617894994933966,667611011446871566,
    190666902948440007,284484438224549607,420649992529607,3856011345068807,
    2394435140311307,123397508703652907,1014133194507,25104770381747307,
    1413786126265007,412057240674880207,1532035896307,97778411287110707,
    1532035894807,190642953181502007,281276086107,59280301497796507,
    166813534427,166813528027,166813477627,639160066381725727,
    244746632336927,12656192044127,166813361827,166813355427] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_22b4 : Piece 7 [3,2,2,2,2,3] [1,3,9,27,81,243,972] 55014523675722 57316507461702 96 :=
  piece [
    166813305027,639101408421453027,1532035889127,1270868130724327,
    12656191871527,377370137141075527,1532035887627,312514828201449227,
    882539220732726827,6544401968586827,5405300654927,749279504738127,
    452638128308733327,135539219031057327,166813361647,166813355247,
    166813304847,629309414732847,493264240329328947,1014132964147,
    12656191871347,279869374012115347,1102487757999267,1701094760867,
    172568653878467,1701094602467,1293069551342567,11946529767,
    159856694613116967,58610007513872967,32312778576808,778129985966828008,
    209839211619792108,324200447166955308,244721343689708,4071378500146508,
    4757048900031408,2909312318708,397588750936901908,2909312317208,
    677048508508,360584749635708,166813527228,166813476828,
    166813470428,66582368179670528,3535796931656676128,20621950160128,
    707990660828715328,408265236695328,650155230500928,166813354628,
    166813304228,565204923166028228,166813297828,3444261381864297928,
    2909312311528,2909312203528,667033117923528,190680148955134728,
    1025516634861970728,1537099423146728,2181973541368328,3834342174025177928,
    290535555176428,2909312310028,2909312202028,1024136905438319628,
    48461939431728,14185348085328,1065911700809328,724221938017328,
    1049763536252528,167516404496528,1856817837160528,678375542128,
    818774374935191728,166813354448,166813304048,1295224952396048,
    166813297648,624778929760617748,2105393657812087348,7732238851383115348,
    3142555858659348,2106123770676286548,87568198420114548,2140771050548,
    313616952760148,893612905701145748,1830403455848068,662353493429668,
    13266255305668,912241391268,2430030626791368,1103295964276968] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_22b5 : Piece 7 [3,2,2,2,2,3] [1,3,9,27,81,243,972] 57316507461702 72057594037927936 70 :=
  piece [
    431705360584968,11946528968,5433201854098172168,1442345689846160168,
    11946472168,893631744311221768,154205300600087368,68301702039209,
    2560579057760100809,1503355629150409,324199427951126509,10130953133796109,
    408234197264109,209821940393259309,4100756951309,236981672996909,
    68301701866609,963779092196792209,9643977554828209,3082799609521809,
    130287759163497909,2909312311509,2909312203509,1017817155939509,
    76929579981694709,483720326937874709,31484665386709,649743164536309,
    483703505894617909,3064828263272409,2909312310009,2909312202009,
    7625040383270831609,281276071709,1067233496501309,281275913309,
    476998534369309,1525595386364509,284947746704509,724286597416509,
    678375542109,262031150052887709,391499845029,391499838629,
    2909312196329,243358467244491529,3081839781431529,3583802787909129,
    30784433490729,2909312194829,2429792961951292429,8962382146129,
    868728818377329,1568514961845329,678375426929,6417610575871120529,
    391499844849,391499838449,1672846979032644149,4542795847194699349,
    4100756663349,510831391172949,30784433490549,1292171544130469,
    1701094588069,936409981377769,6406112755354824969,11946356969,
    1071830165131650569,495892989605968169] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_22 : Ready 7 [3,2,2,2,2,3] :=
  finish (combine (combine (combine (combine (combine c7_22b0 c7_22b1 (by decide)) c7_22b2 (by decide)) c7_22b3 (by decide)) c7_22b4 (by decide)) c7_22b5 (by decide)) (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_23b0 : Piece 7 [3,2,2,2,3,2] [1,3,9,27,81,324,972] 0 30859510031696 96 :=
  piece [
    16259828240,16259821840,1723802611540,8074807398740,
    1723802610040,117092992955243640,24996593340,1417365151972540,
    261302514545860,1104008171460,411796882289160,1771684360,
    16259828221,16259821821,312618547461811521,1624023555750721,
    191405640882021,209503078480427621,985660505201321,787034765860521,
    16259828041,16259821641,588067112613235341,881142659046541,
    16259713041,16259706641,3232867776341,4596540851541,
    3232867774841,147750387291448441,96881854141,1185308630577341,
    506745240113661,121746099371261,610081999984961,1771684161,
    323196691774661,2024650168261,1134618455613961,1771569161,
    233905771097204202,1967413190893802,45259518405811502,702807455142702,
    1204046601906002,343674301038827602,24996593302,404010431332502,
    888426987743422,1314691169368322,639341354391453222,1707823797014122,
    554579080031242,421359448142,59575373842,6392629804242,
    59575367442,59575259442,3232867661142,22299114597142,
    13397158336342,7588091560342,3232867659642,493401930650282042,
    184517223372549242,961861170604761242,24996362942,2430008358690942,
    984624700286142,1121685100297382142,322749015452862,1771669762,
    696719257035462,1474352068393862,3473110917062,196782477273062,
    513112057034762,1771554762,1771453962,445115958071077962,
    8071452781003,209874576471468303,1080564439589903,1707705058090803,
    403929146218103,503317403043703,253465744222623,1184943966896925923,
    693369017751523,3263124473745123,512736376220423,5889362011723,
    786948872725323,1988148196686923,1946344161502443,672370174012509743] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_23b1 : Piece 7 [3,2,2,2,3,2] [1,3,9,27,81,324,972] 30859510031696 48451829377601 96 :=
  piece [
    3857366993367343,858675673040943,6392629803443,59575366643,
    59575258643,59575252243,220319115387050743,1673028231616197943,
    5650188057943,1092306692516343,6075813060543543,2323425548593191543,
    1638897847837943,21215202189143,5042610322593143,2370151544617243,
    314749378628443,5650188056443,593304017722706043,96881832543,
    10069076419743,96881623743,4400674783266143,798670776637343,
    2633815627813343,52733186843743,3180948130506943,282197406943,
    1535166646172063,1315543283035363,1771668963,1771662563,
    1074154050217063,1987516128068263,396206618264263,2024649937863,
    3224283863976363,1708457710147563,633401353879563,1771553963,
    1771453163,69708469285163,1771547563,1771338763,
    4403802293768478763,19978747315697824,107449485718379424,403925164913124,
    135581574698404324,253399905137644,47303599595244,188931952944,
    70982685327076144,6016617022644,6016617016244,15264836733944,
    340596375162417144,97813866271601805,3857037270251405,75289974257105,
    59298984357604305,256914550053981025,209476490320405925,150233714396845,
    117077220471637745,9331907595445,14726033065845,9331907589045,
    9331907481045,9699699146745,493353256530594745,411319151804413945,
    117056429322661945,464634526977130606,241500684009906,9662429859506,
    117808753925852226,954504858715526,9662429845126,1896740346487566726,
    594549169244046,188931931346,2260527407916372946,400894677444558546,
    14726033065046,9331907588246,9331907480246,9331907473846,
    15264836712346,23894109763546,15264836503546,51301020449946,
    51301020349146,14729571109146,2632973964540827546,1719847350907914746] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_23b2 : Piece 7 [3,2,2,2,3,2] [1,3,9,27,81,324,972] 48451829377601 72057594037927936 94 :=
  piece [
    766256974973598746,123422593144241607,59298969612011207,59298956304112907,
    8891765903716107,190678560229822607,5958792961720207,179113303101907,
    76631469883569107,5975661212827,49708931136661727,49705276292043427,
    377465804013673827,256885750053765027,209452537862361027,761931155786727,
    256899574975458727,209464259729725927,65126689258789927,678500625867247,
    238345089769647,140625407492847,184365060056847,437948618547,
    147731471267106547,117070051123837747,40695011252389747,360059474917930408,
    166309096194921708,76944819080355308,818799799964343408,485595145526708,
    15215328368308,5975661212028,2260527343699291328,383573994629076928,
    199314551488782528,194305415578345028,152240992960580228,117799145618840228,
    565254114377041828,1935808173288328,2306278987459528,1337354604439528,
    15215328353928,15215328253128,5378094757128,3219264395457755528,
    996240591560010728,539666766927390728,847630409832848,456207165764048,
    565749168920048,109466921809648,437948712148,437948611348,
    437948503348,4535610115074401748,2036657244616380948,818456951012004948,
    495953079032219348,320987778577482548,154214642011422548,1896740285514524009,
    262092067887067309,130305127969044909,57816490191438509,1971264160659241009,
    1719091163694212209,1163987301093272209,33318489424465809,302316552360309,
    388886643331509,231892376983509,15215328353909,15215328253109,
    5378094757109,483802561195547509,262071476504202709,166287622250910709,
    307118965114037829,1971234334033475429,1637180428853129,15215328238729,
    3828246649251496329,1396753940439484329,792536374975120329,1380688164533649,
    295627912259249,437948596949,5414837128133422549,608244575013736149,
    495940848441532149,254363057357200149] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_23 : Ready 7 [3,2,2,2,3,2] :=
  finish (combine (combine c7_23b0 c7_23b1 (by decide)) c7_23b2 (by decide)) (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_24b0 : Piece 7 [3,2,2,3,2,2] [1,3,9,27,108,324,972] 0 30807954694728 96 :=
  piece [
    186313683389600,74872815484900,190731732937162600,76645097840841900,
    16259823220,16259809620,862264337966520,4424312339320,
    107473109570428220,16259708220,209480186857815420,16259694620,
    452755582542309020,109268283520,169343667058555520,452800845156950720,
    2825308919008320,753016038414385920,109268282020,531615868345320,
    277023019900040,16259708040,1032161309271240,16259694440,
    483856160996840,184549965719547340,340634057285179340,15418561139414540,
    1640196603424140,587884663239601740,504561993040,2404061337416340,
    279972502969350840,1687506166470140,71408953660,209465942328960,
    612501199878660,1399869423749960,402601849738401,186256617801701,
    71372092021,16259708021,14933540439221,16259694421,
    14933540324821,135609873237435321,1553614153723321,639284618483414521,
    2332537696121,377410825191217721,256932501052425021,309845768321,
    309845766821,1399869239430121,612499282952841,493380830618312141,
    194498310461,581881003013761,123450928178620002,343675049451644002,
    1414057850775202,1345218137070402,412104234312164802,784952235579302,
    123432891397435302,402498888470502,260667862048102,97785938289073702,
    581983551166281002,309845768302,309845766802,504905356614102,
    6425807533622,59575368822,59575355222,59575254422,
    4237647011052922,2630774335944122,4424312108922,7588091555322,
    107450201838330622,452753847353941822,309845753922,309845653122,
    309845752422,309845651622,2809567770999722,801261283666922,
    889824428154442,1416655005397642,279956903009273742,587988829918356942,
    869453160568062,447275219262,1029532353207362,482200856914562] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_24b1 : Piece 7 [3,2,2,3,2,2] [1,3,9,27,108,324,972] 30807954694728 54997208672328 96 :=
  piece [
    8071452653603,4521528490340003,130324637909306503,324262175234476903,
    1334252967139303,702379242783303,397618749016752903,1152808996423503,
    96881861303,6425807519223,59575354423,59575253623,
    59575240023,708128020221612123,495992384350750523,432448020752923,
    7491347366567865723,10802822867860923,3264054515372123,2332098231700642523,
    7803082489723,3688206428180923,682716826144876223,1156096669943394623,
    623551440761123,2372107843284323,3146797152258411523,734113889923,
    1329621052381923,1706026373204015523,1398416060522023,734113888423,
    2739137919350923,513093993682123,1620804457323,2702967699615723,
    1396966862939723,1320051896109323,254116025068043,1030425125346443,
    2670946040825656943,7544947986268116143,321006657295659343,1513548782585441743,
    2341423465117743,2437415676685487343,194498281663,194498080063,
    2731534094390563,1476312864465763,1717866400104963,396598335135363,
    1771547363,1783069479954476963,1101870073624,49717530770616924,
    107442999939846624,941880818693924,246913389318444,58985669744,
    45259479846073605,12882080793528905,284535601069638605,309130531013905,
    3711584363225,84193882816810525,169321607899000225,135574116668627425,
    623551440759525,775734843730725,849081634936045,457226418515245,
    58985655345,58985554545,57823372479096106,612298483589106,
    3711584348826,383596420843497726,321014844310940126,190709609152782526,
    682676084310121826,378822774708448226,15313865846726,23957773905926,
    2734740486505126,1617009369567526,5619959771526,1532035629126,
    385830250345646,305870206048046,58985654546,58985553746,
    58985640946,58985439346,2089955075328923346,608218127010476946] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_24b2 : Piece 7 [3,2,2,3,2,2] [1,3,9,27,108,324,972] 54997208672328 72057594037927936 30 :=
  piece [
    154125563402118407,45247428414533707,9327004792027,5643885011227,
    256886279015415327,209453004081490527,209848184575300908,9327004777628,
    5643884896028,1222320120919286528,1025607149769297728,893709996851304928,
    608231879015199328,383564127094619328,147551520128300928,1276760076502249609,
    739559892360544009,324224333232566509,262072332818193709,209847792047400909,
    130293921312735309,130299524640923309,57810694580396909,13955833398429,
    13955833297629,1448091860391619329,1071920679965237729,893690405810064929,
    474513341401384129,243372771840414529] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_24 : Ready 7 [3,2,2,3,2,2] :=
  finish (combine (combine c7_24b0 c7_24b1 (by decide)) c7_24b2 (by decide)) (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_25b0 : Piece 7 [3,2,3,2,2,2] [1,3,9,36,108,324,972] 0 28609198957124 96 :=
  piece [
    186313683392100,123450985022896200,1093879753251400,109268270700,
    421359445100,74872815483600,109268267700,233905774857310900,
    427534345066200,632583047120600,1711840055992700,645141726995900,
    582011491202859900,284520179457378300,777289435575200,24996370400,
    1706984624797600,233819374856879200,16259825720,862264337965220,
    321858232389520,452798417441336720,882698827180755920,815022467396020,
    2428978747050420,1029354490277024820,16259825640,16259710540,
    6098123225740,493380947255881840,694565254333040,33216167384240,
    972480850824340,421359214740,47817371557140,696675265320762040,
    279958125087637240,696645373408965340,117085823607416540,493358260707795740,
    790110403840,1436956192746240,820559547353120640,1104008172860,
    1075774591673760,483305007444960,870988951557060,1477440902840260,
    197403267027460,972434844547560,1771433960,445116711534368360,
    45268152507584001,402601849740901,190717931055549001,685643780155672201,
    720901080368201,581894073427558601,309845755501,309845654701,
    145247393901,343557507260211501,186256617800401,309845752501,
    309845651701,284569396583979701,3856605445026101,1664786514615001,
    404626612882201,512399070493401,97785939874223001,16259825621,
    16259710521,753154410129689721,135583217874121821,2321280311869021,
    33216167384221,309845640321,1329716050798721,47817371557121,
    1553614153722021,209479634745685221,309845637321,209490847889720521,
    14148157768275721,2403960551107821,799265356074221,539491862401952621,
    16259710441,1448607282905641,2024650169661,306300114132861,
    13802257073602,13802256958502,1414057850777702,343635842523145802] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_25b1 : Piece 7 [3,2,3,2,2,2] [1,3,9,36,108,324,972] 28609198957124 48400407077954 96 :=
  piece [
    1927507542013002,1022095448202,309845640302,421359214702,
    20724947749102,412194842227386002,402498888469202,309845637302,
    343654709997560502,581892016416339702,972434697091802,411179778666202,
    343556754792224602,59575371322,2630774335942822,59575371242,
    3473110918462,324274934860336003,702787954083203,209874985182524903,
    1165773604092184103,1093324065200103,4071787690342503,2241925883403,
    2529294814328982603,3756329994377803,584310276567033903,734113877103,
    1926002606061103,584231912402723503,1014132795503,1847638441750703,
    989538450315064403,262094391977747603,21901565481771603,1334252967138003,
    2805136054518903,734113874103,2250722567817925303,1418679980021403,
    2312356128336603,969554697064603,2634912663583003,1133423140151003,
    282197394203,59575369723,59575356923,59575256123,
    708076835368389223,2248433163527288423,8048062262163623,59575369643,
    59575356843,59575256043,3120545178116863,1988686338872063,
    2024649939263,8894208070011204,45255862197320104,190692363917752204,
    154136838477587404,233875749977067404,76626797039585804,495838213430704,
    623082567441904,190690835093917104,33995670157486704,495014316824,
    256916325092345724,135574544917716924,84182117339205024,6545930792504224,
    4236518493075424,1152783080899524,452749743321641924,107421184598432324,
    481709717945644,239761072788844,59304292773612805,190691852503481705,
    97800242885268905,233861902936965005,343613992050680205,190667414362323405,
    397455680131505,233860174936937905,59285105650976305,452728701055558525,
    829518462982445,209874519627179206,166316980851550406,10132545658552106,
    6557874359315306,700817735815851306,262073309603489706,4527170366073078606] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_25b2 : Piece 7 [3,2,3,2,2,2] [1,3,9,36,108,324,972] 48400407077954 72057594037927936 27 :=
  piece [
    1520473593487825806,1629938422056517006,1378015780853106,750741936336306,
    5619959656306,1532035614706,700770802082230706,397616974936721906,
    383565064029956926,3821084335355576126,1812097083671571326,1946329750340846,
    566925167480046,696668347731246,123414367900985607,59289880313364807,
    1852052806427,483804503006776008,262072820344595208,324236606290347208,
    130294245715937608,1852052804828,1852052792028,1852052691228,
    835158204204164809,584249213083640009,483770163158355209] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_25 : Ready 7 [3,2,3,2,2,2] :=
  finish (combine (combine c7_25b0 c7_25b1 (by decide)) c7_25b2 (by decide)) (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_26b0 : Piece 7 [3,3,2,2,2,2] [1,3,12,36,108,324,972] 0 24348321784392 96 :=
  piece [
    16259810000,1723802592600,869888890835800,1723802589600,
    24996572200,632544929743400,16259809620,145660093759776220,
    4424312339420,16259694820,6098123109220,315354759341420,
    2373173028451820,1640195681824620,1873326418607282220,859477163635370420,
    397635039402208820,24028221097020,504478028895420,2368165386012220,
    898752850605820,14869876283640,314596725846840,1053172646346040,
    1710191718970240,776799328469440,3264120944301440,675178774968995840,
    6074450751291840,5043977792663040,159803778367543240,1213488347571794440,
    716551309557637640,24996341840,9777887569040,1202080828841040,
    3603862371487440,5050398323063440,1534136850640,2196878876860,
    428912469979460,1771662660,1538187982634060,598124202784460,
    1664788763304660,404627534367060,1771547860,34123833261460,
    1030485103158880,254133166610080,1508295001669280,2433822824117480,
    958035729168680,1771432680,34123833247080,1771319080,
    12148787255707026280,1990007618358500,1074992226769700,203889930180900,
    33303868085100,749802937680300,1771432300,8953796541378846700,
    1771318700,1277466976179089900,16259809601,540813964914336201,
    432479060243401,16259694801,1156128621151845201,3232867757401,
    3225603779299801,444584460448601,981823783457714201,3232867754401,
    257353963697248801,96881833001,96881631401,774230903196201,
    375640375725801,16259694421,1720273029284821,292949743781741021,
    1303007669876899421,2332537696221,34557956379697821,14869876283241,
    1052392309206441,314971411529641,2139739521545913841,7504749674884949041,
    2341513376301041,2705755565206691441,1067891628219441,1258222008982641] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_26b1 : Piece 7 [3,3,2,2,2,2] [1,3,12,36,108,324,972] 24348321784392 46235626119492 96 :=
  piece [
    3744835561661,483303200992061,1446418704168261,314490483806661,
    1771547461,444418751007405061,31799927478481,494514649297681,
    194498052881,2731490189237081,1476278543952281,1771432281,
    1911826489301022681,1771318681,893672433393425881,59575355602,
    59575254802,59575242002,3232867642202,496268121173402,
    1067846469933402,195496619704739802,2295354745275802,2642734465943002,
    3232867639202,2240869241826002402,8984996478538117602,24996341802,
    2344243193425002,326563627049002,1888349754271402,1397049622391402,
    1534136850602,59575355222,59575254422,59575241622,
    362409876261177822,783297816420821022,4424312109022,933431011521443422,
    684752868411422,525887017366622,9385470966462,1235614131217662,
    714835148100862,1237322519669062,596857002768262,1771432262,
    933430980555678662,1771318662,444418175007377862,59575240403,
    5650188039003,1300268129018203,47729672085403,5650188036003,
    96881602603,940179655413803,34036576145003,59575240023,
    444461927009030623,7803082489823,47729672085023,6057204035263,
    1053000270273863,1771317063,1780991710157968263,495014300804,
    292959550158811404,145647071072526604,378847257160106004,194306831561248404,
    1134616391208604,926881815327004,23899418267804,5408323245404,
    596324207593624,306299229280024,58985640224,58985438624,
    783294519526043424,185860999520685024,9385470966444,14795079121644,
    191178338244844,58985525044,58985424244,2240863085206312244,
    652138151008926644,740031010151734644,254363774288273844,793467700473270805,
    652166926052114005,5424737679084229205,775204038965405,390287143440605] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_26b2 : Piece 7 [3,3,2,2,2,2] [1,3,12,36,108,324,972] 46235626119492 72057594037927936 34 :=
  piece [
    23899418152605,5408323231005,1163257988548151005,467457574972050205,
    1182505456758425,1413601486417625,375065630340825,58985525025,
    58985424225,933506406622312225,292907562112542625,292927276795510625,
    112683003247889825,682656520179587606,1358425771906206,35001233397406,
    14729571088606,1005279822275226,58985409826,1105927061464629026,
    444417551010448226,1852052790407,1852052689607,1852052676807,
    933481168274549007,783249951465936207,292927256409832207,112682989202718607,
    145634979680182607,64615126313105807,1852052675208,1105898128311873808,
    362383310182581008,185860282589584208] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_26 : Ready 7 [3,3,2,2,2,2] :=
  finish (combine (combine c7_26b0 c7_26b1 (by decide)) c7_26b2 (by decide)) (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_27b0 : Piece 7 [4,2,2,2,2,2] [1,4,12,36,108,324,972] 0 63793301431361 96 :=
  piece [
    46287032565276000,162167427175200,1658107974675,28739245289536950,
    154538437586101350,263391593964150,530169797250750,1658107931625,
    574513362225,425481506127300,113595987443700,8962447738500,
    574513361100,113369840697975,105478432575,117205937299749765,
    31565971293679965,69159306256965,62554909365,260792724214365,
    62554904565,12404126032440,574513356840,692309409699240,
    118019930132115,606682365102315,1204348911315,574513355715,
    272306708715,141527929970598915,192115851710790,2026987643190,
    493931069857590,69369431061630,261259975423830,589289353504830,
    62554909230,157633168870230,62554904430,12404126032305,
    154223186214828705,802789059105,368764371667845,73781816814045,
    164742207045,296114150315445,751170500445,342090438645,
    5520465230520,296356761514920,4479841320,36680193161026201,
    28739117541989401,12751687309276876,5724147879151,3498995075551,
    106693541859658351,36669445830304951,113368707129826,48841260352426,
    5724147835966,3498995070166,31565738760207166,14004426372923566,
    169763833420964566,96321356270070766,424985113886641,140717915291041,
    141527364859297441,2116470691831,3497640534031,367550458575031,
    201355938299431,69136897508431,29216696118631,164230718506,
    62209306906,69177781339201306,87692138271351002,46273904562083402,
    57796749882562202,22231803750640802,28734577740345677,12748223526208277,
    5233437523817,5233437486017,2102632863017,1200367739417,
    2102632820417,1200367734617,169763811344078492,96321338630650892,
    24422308314337292,128839967711227803,106680897309438003,87686522271303003] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_27b1 : Piece 7 [4,2,2,2,2,2] [1,4,12,36,108,324,972] 63793301431361 72057594037927936 12 :=
  piece [
    57789012838475403,46273610166164403,36669183091350603,36671865500390478,
    22231703941354878,6817987679617278,291806287208616604,201451832171251804,
    165576122271222004,78689536464787279,62357845556885479,37806073744608679] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c7_27 : Ready 7 [4,2,2,2,2,2] :=
  finish (combine c7_27b0 c7_27b1 (by decide)) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem levels7 : Complete 7 (vectorList 7) :=
  listed (addCase c7_0 (addCase c7_1 (addCase c7_2 (addCase c7_3 (addCase c7_4 (addCase c7_5 (addCase c7_6 (addCase c7_7 (addCase c7_8 (addCase c7_9 (addCase c7_10 (addCase c7_11 (addCase c7_12 (addCase c7_13 (addCase c7_14 (addCase c7_15 (addCase c7_16 (addCase c7_17 (addCase c7_18 (addCase c7_19 (addCase c7_20 (addCase c7_21 (addCase c7_22 (addCase c7_23 (addCase c7_24 (addCase c7_25 (addCase c7_26 (addCase c7_27 noneLeft)))))))))))))))))))))))))))) (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c8_0b0 : Piece 8 [2,2,2,2,2,2,2] [1,2,6,18,54,162,486,1458] 0 2886261578944656 96 :=
  piece [
    31837631956061935899,12007528458953303199,16919806528065196371,73637762059974099351,
    31835285370767265051,2401144866242204943,16918412806892995923,18436435202469142068,
    9094132391166723768,1846138474304880,103582161857313614580,1846138474301352,
    1846138472490732,209971911443788400172,209981909259940402032,61450512647497521072,
    18434964064189063524,80233893486117294504,34686742948380807144,6682227604490418309,
    37542893962037618889,19951670167545286989,1846138474301121,1846138472490501,
    181198131577489385541,181206410154828101001,50308254537853712841,1846138472486973,
    112092239075005554813,37540430060717796345,14158048239945558585,631228415905954650,
    7189576780450147230,7189539000289216662,40394234489079937242,21466904906881094682,
    21466827477928816914,10588789280289999954,10931217281522729479,3409901828643114379,
    7597916788332959551,28981480635147430531,10930166410535745031,1352258038820272123,
    7597137699718531903,31835162160409927180,20519007388750480,881277132136074052,
    153648250280939249032,171075965822456332,31835162188279047424,4801514267246404,
    25499461509515968549,31097382546747049,9093304419308561761,1049012861222059441,
    93227724898943461,42995955154741,103576131260612673433,115470164543195113,
    25497645552787803613,261160690841912551453,505520801692776493,395052862713210809773,
    1037370706789718113,91838079593326753,42995953340593,132302067148394413873,
    132322751343236133205,61450170708637880485,4801514267064985,4801514265432025,
    480991237428262188265,61442989317380938345,311762123123887990,86830219469124650170,
    125448435347518270,86834712352943956402,159966214508487682,19950198778442657782,
    181189178977666624822,653201412946056262,348861578309800447942,508920161446953082,
    45094829318139322,42995953340362,112080661468379226442,181197469347850603054,
    6681094042149085294,57523158810500734,181180913135151311614,348890142806952539626,
    181189179013896500266,112091757093494446906,19948882273023481786,7189536481611878731] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c8_0b1 : Piece 8 [2,2,2,2,2,2,2] [1,2,6,18,54,162,486,1458] 2886261578944656 3414062023591056 96 :=
  piece [
    1429076830765711,40394111293353860743,21466750036435409623,1429076830584523,
    1429076828951563,194963298447199576603,40389658075740528283,194963616854020398595,
    120607613650474023235,54129353119532417875,15233308118597286355,49270122819406369820,
    201817322017692320,69533573886430292,3567038311096472,49265429648818898972,
    96228894754064,66746131543900244,38317013468411141921,128756412894461,
    128756412851621,303981470704140161,131177325849103193,741442781940160807733,
    3567038311081373,2820393130724872313,38314226026068611873,122285186498813,
    544163343647765,126238906444229105,126484155261632345,799284453197068085,
    403638372824415290,128756412894230,128756412851390,11128229426330,
    32092137136502,32092136970182,128756412713042,2430462430034242802,
    128756412670202,741003418225599191882,325396508739542,1265286010411619702,
    32092137132974,32092136966654,283451813520181707914,880951980876074,
    32092135322354,22067296634694194,32092135156034,22067296632894914,
    123622389976601294,1924164962523621134,3004045442510003054,7148866400948610608174,
    2691551523859902728054,127475161041820999094,279905057733106324934,615507643926812825414,
    12584878521632594,11128225798034,2344433184602848754,1452463664828919095474,
    609585108153207146,96228894391226,224977949704527686,1438102742246,
    289844717742494126,593347737033833966,1728654285774942206,124137570661948286,
    383983717364112266,168483279608322506,1438100931626,771898306167872928746,
    929877663386848187531,174298250527401568871,1539686399981602511,700805574203051,
    700805574160211,122285186498351,32092137132743,32092136966423,
    2129511854658388856483,156142588939231043,32092135322123,739239887564765209163,
    32092135155803,4891570423895352990683,700805574021863,700805572388903,
    646708482507116423,4883939389808197923143,700805573979023,700805572346063] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c8_0b2 : Piece 8 [2,2,2,2,2,2,2] [1,2,6,18,54,162,486,1458] 3414062023591056 5102877022638216 96 :=
  piece [
    1426525604991781070303,15002463062109977183,4677150123641963,508428514899794603,
    815572165813005323,960124726477056042443,32092135318595,2966029903820604035,
    32092135152275,931709027229147155,1711569029863863157535,7183918479378567022175,
    160510558812095,1406539638137826086015,942827679954490367,14496355491763007,
    518123072685647,518123069419727,2048129436777337307,592661976744638747,
    1438100927867,179687421652343036987,225839031086878021472,75353209836490794812,
    771669108621924665252,388485065053150592,3555911540937884,3555911540771564,
    1749189230277091100024,302885280014101775384,173931712063893680864,98179074822414454304,
    3304243147489894320944,615507643928206280624,1266983187280636604,1924164965310478844,
    5954047413739703542364,294950188478124115484,2095708066517894936,593347738427289176,
    221409520857914216,124137572055403496,230015618137076,230015616504116,
    1155400014315304223636,101429624966738108756,2185913954882882829,1352258021402038929,
    407848883149641,21303849533610465741,407848883146113,407848881335493,
    51335373319758492933,51338964344939102793,15400390147256394633,7597089006681876285,
    28979016720589748865,10929115338193959105,16918331050553402130,45874107444775830,
    5665791353244862542,500832574405502622,129085405664927442,42995955154722,
    56394481689702811014,56743879992577494,16916941405249237194,192685782768870804234,
    217795293864763674,239648456800828486554,1292313301197993294,127269448935310734,
    42995953340574,95037832664189428254,95054707243300869186,42659228233014834066,
    4801514267064966,4801514265432006,362579524411703973846,42653537190266256726,
    4080963951286020711,215448416644075191,175763841264728811,42995955154491,
    34684278726565477215,1031794400767205295,5913311465226735,834395323426540515,
    42995951526195,581857339348134053235,4801514265250587,581904096124697551467,
    167405813537074350507,27595357948358356152,38435972717588232,9840632852722529532] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c8_0b3 : Piece 8 [2,2,2,2,2,2,2] [1,2,6,18,54,162,486,1458] 5102877022638216 5648337835934856 96 :=
  piece [
    112086199214587802172,115392484068091212,143181379196245990092,825786094247836032,
    91838080290055872,42995953340112,66494916280045184592,27593633041646148984,
    1296202080029342664,5913311465226504,398065320004645884,42995951525964,
    520505137580789688204,282635650244440315056,114076204390983936,5913311465222976,
    427575806879563211628,143194987683958098108,66498506998663005948,21466745734827025293,
    10588691871921348573,1429076830584273,1429076828951313,120607141267806693153,
    21464116987278844833,1429076828770125,244500692075795042205,93421874981689422045,
    244501062365282257797,71554024665315569877,40389540746475703317,26183983713667143970,
    12915664011889000870,8307867909982,147109192688990643682,8307867906454,
    8307866095834,9224723751496474,3715488267962480734,87270457747929698974,
    66591273637715026,3432488677421206,121790692047801046,132542470513368871,
    128756412894211,128756412851371,42908864287111,8307867894883,
    8307867728563,128756412713023,1022216796873308383,128756412670183,
    275021920649183313463,726534406448323,1565362829825258083,8307867891355,
    8307867725035,355202647832812971895,392515257746455,8307866080735,
    9224723751481375,8307865914415,9224723749682095,168723234677714875,
    2346985579637867515,1039103625877523035,4858075311215690019355,821192495006367771235,
    52994956830628135075,127719394763640436915,215263623341806476595,29999092839776575,
    42908860658815,2841626841073408735,1185124161769306391455,221074645441680727,
    31986930736807,294499018482236467,1438102742227,123908470644849307,
    280867057251133147,930805530582423787,65352171391689067,808543177890902647,
    392961377852207287,1438100931607,615482160565824691927,220068468735951261052,
    1613909105492816332,128756412712792,9977660610716152,128756412669952,
    1748663274561624100432,93219597548144092,502206523793891452,89903979683956] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c8_0b4 : Piece 8 [2,2,2,2,2,2,2] [1,2,6,18,54,162,486,1458] 5648337835934856 6760975452095136 96 :=
  piece [
    89903979517636,89903977884676,90439830377186896,7183619417223740656,
    15672213481933936,2467087217056482833656,361331309111432299336,54097111378959863176,
    4799651210288596,1939441296181571956,10022588932362094363636,584089012339636528,
    2931469330831988608,3432488673792448,171058964224742668,1438099117228,
    2084709201848340875308,929586231883038674893,495940128703353373,2085818294089976233,
    392515257745993,370923688481642387473,2727541558278648913,1039740404682541153,
    7171701256774366532833,700805574021613,700805572388653,3383620052088973,
    567300456574047535693,700805573978773,700805572345813,3316212140967348148453,
    1452498089591195109733,1267412547593369713,42908860658353,299915995657254673,
    287412004649873149393,89903979683725,89903979517405,89903977884445,
    700805572207465,1588627136283759625,15672213481933705,700805572164625,
    1366702109024378327905,10037440660110554672545,2700275322896365,650077200091504525,
    7160998227668714817805,89903979680197,89903979513877,89903977880917,
    2686584111536134271137,392515254117697,15672213481930177,2023333420441507969,
    1012472241386449,123902912132483089,1708002465871119709,1438099113469,
    613990438110879770749,1156261480635046838434,489398640701019241714,174293358867610171774,
    55389404028795810334,1414946156858754685414,959825364566325622054,38104792423336810294,
    7619650175694785974,168723236071113154,300397896347816194,858269225430402338914,
    75344068728803520034,227092379805084704866,4865736084611512128946,2084031959097336787186,
    1026590156038905406,7123249821190392319966,599778592825195518046,3497848270722461338,
    363962725508195818,592685980470850858,230015616322678,1406598149399062262038,
    234612508007697511318,35918510909112851,42887265726191,42887265683351,
    11128229426291,8307867894863,8307867728543,42887265545003,
    806022684003490763,42887265502163,87273714559586903843,128601041955503] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c8_0b5 : Piece 8 [2,2,2,2,2,2,2] [1,2,6,18,54,162,486,1458] 6760975452095136 6791726580909216 96 :=
  piece [
    496176293572682063,8307867891335,8307867725015,87277631705080203875,
    154009376728835,8307866080715,9224723751481355,8307865914395,
    9224723749682075,89045870230418855,1266539074413784295,640677834248147015,
    683028815721763625735,370924263686315585615,26179802575931450255,49262854228959182495,
    113942233682727583775,12584878521632555,11128225797995,806631792201280715,
    237743558660411370635,480519395070192707,96228894391187,381059632426998047,
    1438102742207,221245968461591687,364203513168118727,1416266056458097367,
    90848421189762647,497322922375805027,300219858942940067,1438100931587,
    147075192775001203907,8307867713444,1155912870588317696384,375155864876698064,
    90289236457928744,12823661691777284,502177194264634964,8307867709916,
    121011622544648342456,2412345423893603336,8307865899296,9224723749666976,
    4666864304432636,4007755278288923516,16169568338122316,7136688803030308385036,
    4666864304389796,72091171718403223076,122285186135936,122285182870016,
    62814533080542416,782752695704744336,381087305133083288,618464196035661428,
    1438102727108,9483423633730268,217818477560633948,62930939875354808,
    502639577465298488,1438100916488,28870066206532808,16189468330951613,
    40043980027399462553,635351985113203433,1278101779388782913,11128229063453,
    296139485035719533,89903979502517,89903977869557,89903977703237,
    4666864302618257,166376356058124497,79638335228467937,599769983593924856417,
    9853545962027468657,3472085728058846897,4666864302575417,4961496076688559521657,
    584074693958251924937,11128225435157,12584878518003797,12803761697147237,
    5500688686932479717,5580264833270099957,298596797266997,46120024434552689,
    369520168259063729,2072306153854955009,12843578400490829,296792368043433869,
    1438099102109,28870066206351389,1438097302829,18332625955455950153069] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c8_0b6 : Piece 8 [2,2,2,2,2,2,2] [1,2,6,18,54,162,486,1458] 6791726580909216 9580122730680456 96 :=
  piece [
    16189468330947854,174288484127200501994,156132501688066874,16189468329137234,
    4597151216049922514,75348410454352668974,1382793079854254,378909751294646654,
    858201483830627680574,4038480395242674134,1382793079811414,122285186135474,
    122285182869554,496398256293361154,485774211909531074,89903979502286,
    89903977869326,89903977703006,4960450490842673811626,1382793079673066,
    629573047140115706,293143109302165688186,1950223876491231626,4986357566209157066,
    168494400805851986,1382793079630226,3310903743629976763106,12823661688148526,
    7736008364345966,299893371451854206,1855294663584882686,1869967766667002126,
    298596797266766,89903979498758,89903977865798,89903977699478,
    584083290472119081698,3310180475477585288738,3541490229089910578,5965390335516615393458,
    854860148642498,477595664029883138,5720398456967905730,1151914513393095170,
    518123069056850,4198213715830624670,1416229709464844510,1438099098350,
    10005804933118952402030,1438097299070,1701677299422656312510,2128872228036106080995,
    363703861668336716735,224994216448509593615,7135383987483904852775,1451989571112060780455,
    807905423664442115,497100979855006595,29928225684890195,4554655997226515,
    473885138769873662627,293154436070111120867,5964220387634228708147,5712501826775703167,
    1889720095418025407,29928225683076047,4554655997045327,10003871288276867062367,
    2358539248498797986207,2048197193728955099,2963153728086221339,285351835314477419,
    230015616141239,230015614508279,18329259034856999187719,2358539979095030545799,
    1701747434522704895639,489580110016142149079,452865552608274252,3409498140027468432,
    2185633834048602132,407848883145864,407848881335244,28976786878610422284,
    28979016692023838544,7596358409749309584,407848881331716,21300303110270111556,
    10929053522255287488,3409094764940022528,58523975251875153,31830468403872918933,
    90444120143287833,31832703526365940365,115470163846465245,8344417428948219345] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c8_0b7 : Piece 8 [2,2,2,2,2,2,2] [1,2,6,18,54,162,486,1458] 9580122730680456 10143141135405186 96 :=
  piece [
    73623485068571104785,386775065559931425,153622765959855929505,300568848711042645,
    30530512889614485,42995953340325,56383538978617780005,73627977952390411017,
    2400584370267498057,39002842369278297,73619009171019273177,153639309963065646789,
    73623485100620602629,56390720385200955669,8343686866155347349,18433492411722829734,
    56743880689306614,6173140361989543914,61442810545624922154,159870107625652794,
    103553457644276268474,393377092717372014,45094828621409454,42995953340094,
    46474920277992032574,18432176132043915366,1614798456438053046,5913311465226486,
    171070084725906666,42995951525946,395034765189023025786,209950378800210753438,
    158145200915252718,5913311465222958,261147811688656677210,103564553687427378090,
    46477765821310577130,37537965532341623355,1039020544191785595,25741979520836235,
    37533506462898191115,181180250887397562807,215566052466106887,5913311465222727,
    40389417536816852496,21464035256718182736,15233184463031143776,3045996418463679456,
    93421662300800439948,40389423403278104028,21464039558324752668,90574025956068193,
    49265429034303447973,26181196271324613673,8307867906205,8307866095585,
    237769041060611253025,237785598215287107685,769722776960431525,8307866092057,
    358414090811710297,121556033520150229,492031244443669,72098088249993333094,
    40045442586151360834,295304694828207274,311979585255814,311979585212974,
    122285186498314,8307867891106,8307867724786,741218623048615640446,
    212996220381592606,8307866080486,166750417991185273126,8307865914166,
    542802882163211742646,311979585074626,311979583441666,500238422909055586,
    2672281649748478351906,311979585031786,311979583398826,347983432020717710266,
    3363460116662796346,2622861002125126,392961313753087366,1277721093300659686,
    615482160547709725606,8307866076958,725927278352987998,8307865910638,
    214056451945755118,725274659606191247098,2702022230534389658938,160510558812058] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c8_0b8 : Piece 8 [2,2,2,2,2,2,2] [1,2,6,18,54,162,486,1458] 10143141135405186 11264574544302216 96 :=
  piece [
    763700156178600441178,284952285974938330,3320187011922970,89727708679210,
    89727705413290,905905888958406070,280443201798955510,1438100927830,
    101427278087425417750,741218647541448012475,641381779181874955,1177379266620632215,
    880951980875575,287331207936377305855,1539608985657202495,1305813823678899535,
    4909802479248817412815,311979585074395,311979583441435,6015227680920955,
    456083338492987663675,311979585031555,311979583398595,2701443838282458004435,
    960136701023076568915,383983685314553695,11128225797535,392597198685049855,
    224972035279259562175,89903979683707,89903979517387,89903977884427,
    311979583260247,2942876040103734007,15672213481933687,311979583217407,
    1107217545857830123087,7197481538949594608527,700442576029147,824181396385168507,
    5975637605214540475387,89903979680179,89903979513859,89903977880899,
    714717001104118405519,880951977247279,15672213481930159,1666196612223466351,
    492031244080831,65197313483689471,584040009953391691,1438099113451,
    489571831908400941931,1131739527691733417296,4908757796301787758736,382842056230569376,
    18044577914128442656,3515504396951451436,567324406818479316076,160510558811596,
    133475267214724203916,89903979679948,89903979513628,89903977880668,
    7196007005429085061288,113929923921093448,15672213481929928,2671743043922649753637,
    771648344474577848677,763412356993048364917,179612009081974391797,363686974331413176577,
    224983110806513073217,75348410469680504737,8864180312109461857,9203295135657889,
    9203295135491569,9203295133858609,5974466519600588175229,489596666229538184989,
    101429507623538695069,26182508022956085074,12914832996716109614,90560404193832854,
    122255227182194,122255227139354,40187436655094,8307867891086,
    8307867724766,147103152443978187626,112535963776139786,8307866080466,
    87266695722314789906,8307865914146,298185836978172760226,122255227001006] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c8_0b9 : Piece 8 [2,2,2,2,2,2,2] [1,2,6,18,54,162,486,1458] 11264574544302216 11277974538306696 96 :=
  piece [
    122255225368046,382515643986629966,370863451738240303886,122255226958166,
    122255225325206,113946319616543380646,1363517747220357926,674350751053106,
    88887123176287346,387705119462675666,113928382053802890386,8307866076938,
    906838294311343178,8307865910618,280866672654651098,187916806504802005478,
    561104517145589422118,53425298594438,237743558189422213958,600975877577415110,
    5656595883071750,229980781504790,229980778238870,1122755276017023650,
    363702670488600290,1438100927810,36207126655310185730,8307867709667,
    9096235837304553407,5891889822006287,8307865899047,215257833919450037927,
    1711550367318445558787,674713743784067,215219609247965267,1118236899230120493587,
    166147522191704747,674713743741227,29359149488913287,1229234920998280967,
    798647603325284567,161688452746625687,8307865895519,584737526856280799,
    214373288607245145659,3316889288807057777339,1613037857667136139,47939917718948182859,
    601293775785284891,1926695052930971,2023973362400349431,217462376275137911,
    1438100912711,1451937631380724205831,16189468330947836,133485868293508924376,
    212984487455113256,16189468329137216,2727418128447816896,55387582999876553756,
    674713743783836,495736678084310636,567287562086470125356,2304453882848542916,
    674713743740996,40187436292256,40187433026336,383203791282231536,
    285529944470158256,89903979502268,89903977869308,89903977702988,
    1592523685024483923608,674713743602648,1022535676072992488,227078527806194840168,
    3542267245626841208,5947555398240830648,88895276305717568,674713743559808,
    2687160616241676033488,4654792765511708,2545446675910748,168260270397428588,
    975079788496914668,2283263091039002108,298596797266748,89903979498740,
    89903977865780,89903977699460,283434456558242947280,882203126071068968720,
    5113010575746332960,4866683880385651598240,1749000427663280,618709015640487920] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c8_0b10 : Piece 8 [2,2,2,2,2,2,2] [1,2,6,18,54,162,486,1458] 11277974538306696 13520738579661456 96 :=
  piece [
    4111677440055150512,930392597060007152,229980777876032,1381181567194375052,
    466584766834796492,1438099098332,7124554569917642027612,1438097299052,
    1406517697396729419692,16189468329133457,7173173316130034584337,224988437057664306797,
    858218394273195108077,113921320705791677,5682293041943561597,89903979498509,
    89903977865549,89903977699229,55173360514014729449,10039480239809434798889,
    5891889818377529,1647065435722283034809,210649341760187849,997689092494618889,
    4857124609417227024998,959800493855002818278,700282201428167881538,287418502507585415618,
    363686655942707139218,75343945533075629138,9203295135476450,9203295133843490,
    9203295133677170,10020655130571914348990,7159564552231520511230,1647135548014193005070,
    473868251432948305550,614010048217612127390,234612304172485553630,49262736006489228435,
    112526882602713315,201787969496216175,154009376728335,26179651504053971415,
    201765139057253655,212866263588051495,298165073300423511975,122255227000755,
    122255225367795,877639726546515,87255589782117487635,122255226957915,
    122255225324955,237776339943467149995,113932857197493304875,293030664321190455,
    11128225797495,168277298470681815,49253818732243549335,29370707690067,
    29370707523747,29370705890787,122255225186607,1013607566295701967,
    5666451805376847,122255225143767,147091594937302123047,683068022935646134887,
    311735031113907,299744994522794067,561035685722768923347,29370707686539,
    29370707520219,29370705887259,237768367546041311079,154009373100039,
    5666451805373319,1363177517643619911,492031244080791,90656763417750231,
    918340971847446051,1438099113411,147074951583935009091,5890777841744616,
    75348292817135356356,112527360559023636,5890777839933996,1126370918532802476,
    40042586067249065736,674713743783816,212866850234179416,456072558447367629336,
    2794775887571672496,674713743740976,122285186135436,122285182869516] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c8_0b11 : Piece 8 [2,2,2,2,2,2,2] [1,2,6,18,54,162,486,1458] 13520738579661456 18596083716608136 96 :=
  piece [
    807269586837860316,374633066161428636,29370707508648,29370705875688,
    29370705709368,2692127342247771699588,674713743602628,486369102626342868,
    173916844112014251348,1576192053391090788,3447953220560760228,123435736114722348,
    674713743559788,821139407073705902268,12823661688148488,4553720290995528,
    392571366736570968,1217702805937612248,2769983484473555688,298596797266728,
    29370707505120,29370705872160,29370705705840,279895672434240816060,
    1426824459409548143100,2921578677931811340,3304847991984744475020,854860148642460,
    364376366879079900,1646227694625486492,363489553443111132,89727705050412,
    1687369347584704632,592649240525554872,1438099098312,5955106443253548913992,
    1438097299032,1155314194044147858072,37299724483649217,935278097368053837057,
    5017052834568704337,75346063575734892957,674713743602397,1013913692560416237,
    75341604506291460717,24531363762687357,997357479861124797,1905502439401141317,
    674713743559557,7185302804203382894037,11128225434657,491533884610438497,
    170613029411213937,1837780322277695217,798684847699168257,298596797266497,
    37299724483645458,4892546038762121071698,1564613450443478178,363678058938342594798,
    8864151487710843438,210637608835522878,363661502725643303358,854860148641998,
    206178539392090638,7147430351575307732199,4882891800836842905639,1405939218729425862519,
    858234741662096646339,567311528212851096579,456102550412484608019,174274818659542513299,
    133478516302435007139,75343834056339281379,21128000530056976,452788215620803156,
    452780481923872588,3409065930787162768,2185353595467072208,2185332047712362440,
    1351879780833155080,497370402954182677,311979585210457,3744782297450180689,
    2400541255946340769,311979585029269,311979583396309,31827892719255909349,
    12003324132661315429,31828004209926664141,23396189991375955981,8343589457089966621,
    3744438462084063901,2615770363472958058,1618142460843895738,311979585029038] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c8_0b12 : Piece 8 [2,2,2,2,2,2,2] [1,2,6,18,54,162,486,1458] 18596083716608136 20271773763784836 96 :=
  piece [
    311979583396078,25493811839967352318,9091015288423459198,311979583214890,
    61438714690382478970,34679584970028423610,61438877918799870562,18430704742941195442,
    13079573279558743282,14155818778383783679,9839071263610867519,4415875292179822159,
    1751131952966559439,37533266215902347131,14155822414613585611,9839074306923779851,
    769791599217210917,90560404193787497,228024366783329,49260501205188326309,
    26178408377501355749,63803328256469981,31067285925480221,8481963789036613418,
    5682807107164593158,72091048494113061998,87574469283646538,228024366768230,
    228024366601910,131755503939610075970,38254973909946824930,18898139377448125610,
    12830463831460822250,166749806869449360890,72088824547160840570,292866762166434950,
    383584123428449990,759917235628994518310,127512834297490829030,213543850564166882,
    87206127861637922,21422335438835762,14061929953041842,29283618226622,
    29283616593662,179690328400575109982,38253119053406915102,131755509514143619199,
    74529984446766985679,19752177266546011739,8864497381216002299,287321814528974442179,
    225823984731115702019,7619607060676944659,2796538871714485139,29394263964201119,
    43484534628737759,174278904223396726079,40040030473522099199,52174294750209920831,
    953028368478241786511,599562686605189497551,166253131766092571,1185420894121496422331,
    287416004457434218811,893072015460950903,87110551191491783,119209127031375623,
    29283616412243,302867671791961007603,101427160744226004083,759917871936810489620,
    380626281315361419860,234513434494542476900,101384910769354295780,133478500758401592560,
    100968919621214135600,19751404075747371920,5682293041943516240,3309051879273872,
    3309051879107552,3309051877474592,1793290339994835183212,135925788798238952972,
    53902887129806791052,3715463267912946198,2298438298375569138,26178326859443225178,
    42705255810814518,228024366768210,228024366601890,36212191195320763950,
    12913183319385512910,8767099012952221590,5795209823982723030,87266183120931236070] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c8_0b13 : Piece 8 [2,2,2,2,2,2,2] [1,2,6,18,54,162,486,1458] 20271773763784836 22527937029096096 96 :=
  piece [
    36208846517698280550,119879461719926130,163788909254350770,147085323534131503890,
    26175702427438003410,280255550920704462,119443520805388302,31797859863981342,
    21460126745803422,29283618226602,29283616593642,66011366163754597962,
    12911819580573347082,228024366586791,233489753803581184131,98176258568217728211,
    38311283222781000171,18897408803507628651,1228345608372807111,782064977607185991,
    4532214341709591,1336509330666711,121555711630878243,63957972961564323,
    29283618045183,29283614779263,1793796543358560733263,380614954982173383183,
    233489761223054708160,40042500034383078300,28416815379024723180,953297897556207566340,
    380620492711660409220,119788677156134880,86180509131435360,4532214341709360,
    1336509330666480,98174146377390244992,72166499803331312832,1185745078090225104912,
    790011959730519132,374411506150242972,4532214339895212,1336509330485292,
    1793779632268729692732,953277931421342363772,575467028826875064,724774799107872504,
    63880770444429384,29283616230804,29283614597844,2642069031064156525284,
    953278301710829579364,386919087186249503604,179683318009753899444,1185757053203385322581,
    486258314554043490261,224976839385227305521,133474910070436238001,100968641844878115201,
    40039948742959622721,3309051879092433,3309051877459473,3309051877293153,
    2642070492213424249773,2183802971359233528813,473867258060273427453,227078315125303998333,
    179686737713306303373,101427043401026590413,18578656633510281559,12913180085863619239,
    5795553659347022899,2298236034985256659,49258148738800957339,36208745882773385179,
    1363495306259933419,409004459494414699,19306332099695479,29356472652334519,
    49257925785328610839,8766043363093535959,12912498406316250391,147080006495138919271,
    113932449559119129511,87570153738508531,187901803668165382291,49253701402978724371,
    566526674027030863,62486810297661343,87014708369353183,29283616412203,
    87262258588012194763,26175624998483911243,72090696184431514540,28416811742096377480] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c8_0b14 : Piece 8 [2,2,2,2,2,2,2] [1,2,6,18,54,162,486,1458] 22527937029096096 72057594037927936 81 :=
  piece [
    19751352326854860760,347957247753934151920,166740829594944550000,163794791047085260,
    119884519973374540,4532214341709340,1336509330666460,52991123117807544172,
    38309966704820740012,347948981911417028092,994291160364816712,485512903474665352,
    4532214339895192,1336509330485272,1464033172259519599912,760322862840037806952,
    271082933642497444,351901880469389284,31018581040614964,29283616230784,
    29283614597824,2184419369661128422864,760323181246858628944,302861882787640473184,
    135920097769426597024,1186080365904781732741,599554065110781085381,17980446144269155861,
    87497027089699681,42753960689692321,4532214339894961,1336509330485041,
    363660509842767478081,224965522667602696321,1794288092412090029782,1464034157242180243222,
    489355594548143910502,287410848007673958322,224971291589389387762,133474575872240480002,
    75341481310563524482,40039798160882648722,28414840503146839762,49255684238293919960,
    26175538714100581400,26176782092172371240,8766002896343447720,18576616506123672500,
    12911716084181783540,3714884657666610260,769567949008354580,961039662480212,
    961039662313892,961039660680932,147074197809602607152,26176786632757180112,
    8766005582930790992,166740217719349066541,72084007580266434221,75341240755616886281,
    40038473038315789961,40039716416389212761,13408671640253453081,961039662298793,
    961039660665833,961039660499513,953816974339100838533,760537724293807243973,
    227077703617581747413,98169569964050833493,101426808713236300133,53901415727466257573,
    953816988053526298562,760537736540223436802,302723177424113382482,133470806427152185502,
    100962801766096056542,75341246622774867182,40038477340619089262,28414778674667039102,
    19749894222985322942] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem c8_0 : Ready 8 [2,2,2,2,2,2,2] :=
  finish (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine c8_0b0 c8_0b1 (by decide)) c8_0b2 (by decide)) c8_0b3 (by decide)) c8_0b4 (by decide)) c8_0b5 (by decide)) c8_0b6 (by decide)) c8_0b7 (by decide)) c8_0b8 (by decide)) c8_0b9 (by decide)) c8_0b10 (by decide)) c8_0b11 (by decide)) c8_0b12 (by decide)) c8_0b13 (by decide)) c8_0b14 (by decide)) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem levels8 : Complete 8 (vectorList 8) :=
  listed (addCase c8_0 noneLeft) (by decide +kernel)

/-- Every admissible graph on eleven to fourteen edges has a checked chart. -/
private theorem all_graphs {m : Nat} {g : Graph} (lo : 2 ≤ m) (len : g.length+1 = m)
    (fit : rowsFit m 0 g) (minEdges : 11 ≤ total m g) (bound : total m g ≤ 14) (flow : balance m g = true) :
    ∃ c : Chart, c.g = g ∧ valid m c = true := by
  have twice := row_min_total fit
  have upper : m ≤ 8 := by omega
  have h : Complete m (vectorList m) := by
    interval_cases m
    · exact levels2
    · exact levels3
    · exact levels4
    · exact levels5
    · exact levels6
    · exact levels7
    · exact levels8
  have entry : degreesOf m g ∈ vectorList m := by
    apply List.mem_flatMap.mpr
    refine ⟨total m g,by simp only [List.mem_cons, List.mem_singleton]; omega,?_⟩
    rw [show m-1=g.length by omega]
    exact degVectors_cover fit
  exact h _ entry g fit flow rfl

theorem lower {n : ℕ} (lo : 11 ≤ n) (hi : n ≤ 14)
    (dissection : OMA.S_oeis_a290653.HasPerfectDissection n) : False := by
  obtain ⟨L,s,b,pos,inj,nz,_,compat,axes⟩ :=
    TriangleHeight.euclidean_profiles n (by omega) hi dissection
  have positive : (0 : ℤ) < L := by exact_mod_cast pos
  have classify (k : Fin 3) : TableRep n L s (b k) := by
    obtain ⟨P⟩ := strong_pack_profile (by omega) positive inj nz (axes k).1 (axes k).2
    obtain ⟨c,hg,ok⟩ := all_graphs P.enough P.len P.fit (lo.trans P.size.ge) (P.size.le.trans hi) P.balanced
    exact realized_chart P positive hg ok
  obtain ⟨i,conflict⟩ := incompatible_table_axes positive classify
  exact conflict (compat i)

end TriangleHeight.Compact

theorem OMA.solution : OMA.R_oeis_a290653_R3.H2 := by
  intro n lo hi
  exact TriangleHeight.Compact.lower (n := n) (by omega) (by omega)
