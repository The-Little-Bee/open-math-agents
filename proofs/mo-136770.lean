import OMAStatements.S_mo_136770
import Mathlib

namespace OMA.S_mo_136770

private def unitMat {n : ℕ} (r s : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun p q => if p = r ∧ q = s then (1 : ℂ) else 0

private lemma unitMat_mul {n : ℕ} (r s p q : Fin n) :
    unitMat r s * unitMat p q = if s = p then unitMat r q else 0 := by
  ext a b
  simp only [Matrix.mul_apply, unitMat, Matrix.of_apply]
  split_ifs with hsp
  · subst hsp
    rw [Finset.sum_eq_single s]
    · by_cases ha : a = r <;> by_cases hb : b = q <;> simp [ha, hb]
    · intro k _ hks; simp [hks]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  · simp only [Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hks : k = s
    · subst hks; simp [hsp]
    · simp [hks]

private lemma unitMat_sum_diag (n : ℕ) :
    ∑ j : Fin n, unitMat j j = 1 := by
  ext r s
  simp only [Matrix.sum_apply, unitMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hrs : r = s
  · subst hrs
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hjr; simp [Ne.symm hjr]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · simp only [hrs, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · exact absurd (h.1.trans h.2.symm) hrs
    · rfl

private lemma mat_decomp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A = ∑ r : Fin n, ∑ s : Fin n, A r s • unitMat r s := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, unitMat, Matrix.of_apply]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro s _ hsq; simp [Ne.symm hsq]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  · intro r _ hrp
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [Ne.symm hrp]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private lemma circle_exp_mul (s t : ℝ) :
    Circle.exp (s + t) = Circle.exp s * Circle.exp t := by
  ext; simp

private lemma deriv_inner_of_derivation {n : ℕ} (hn : 0 < n)
    (δ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (hder : ∀ A B : Matrix (Fin n) (Fin n) ℂ, δ (A * B) = δ A * B + A * δ B)
    (hstar : ∀ A : Matrix (Fin n) (Fin n) ℂ, δ (star A) = star (δ A)) :
    ∃ X : Matrix (Fin n) (Fin n) ℂ,
      star X = -X ∧ ∀ A : Matrix (Fin n) (Fin n) ℂ, δ A = X * A - A * X := by
  let i0 : Fin n := ⟨0, hn⟩
  let X0 : Matrix (Fin n) (Fin n) ℂ := ∑ j : Fin n, δ (unitMat j i0) * unitMat i0 j
  have hX0_E : ∀ r s : Fin n, δ (unitMat r s) = X0 * unitMat r s - unitMat r s * X0 := by
    intro r s
    have h1 : X0 * unitMat r s = δ (unitMat r i0) * unitMat i0 s := by
      simp only [X0, Finset.sum_mul, Matrix.mul_assoc, unitMat_mul, mul_ite, mul_zero]
      simp
    have h2 : unitMat r s * X0 = δ (unitMat r i0) * unitMat i0 s - δ (unitMat r s) := by
      have hsum : unitMat r s * X0 = ∑ j : Fin n, (unitMat r s * δ (unitMat j i0)) * unitMat i0 j := by
        simp only [X0, Finset.mul_sum, Matrix.mul_assoc]
      rw [hsum]
      have hterm : ∀ j : Fin n, (unitMat r s * δ (unitMat j i0)) * unitMat i0 j =
          δ (unitMat r s * unitMat j i0) * unitMat i0 j -
          δ (unitMat r s) * (unitMat j i0 * unitMat i0 j) := by
        intro j
        have hd := hder (unitMat r s) (unitMat j i0)
        calc (unitMat r s * δ (unitMat j i0)) * unitMat i0 j
            = (δ (unitMat r s * unitMat j i0) - δ (unitMat r s) * unitMat j i0) * unitMat i0 j := by
                rw [hd, add_sub_cancel_left]
          _ = δ (unitMat r s * unitMat j i0) * unitMat i0 j -
              δ (unitMat r s) * (unitMat j i0 * unitMat i0 j) := by
                rw [sub_mul, Matrix.mul_assoc]
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hs1 : ∑ j : Fin n, δ (unitMat r s * unitMat j i0) * unitMat i0 j =
          δ (unitMat r i0) * unitMat i0 s := by
        simp only [unitMat_mul]
        rw [Finset.sum_eq_single s]
        · simp
        · intro j _ hjs; simp [Ne.symm hjs]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      have hs2 : ∑ j : Fin n, δ (unitMat r s) * (unitMat j i0 * unitMat i0 j) =
          δ (unitMat r s) := by
        simp only [unitMat_mul, ↓reduceIte, ← Finset.mul_sum, unitMat_sum_diag, Matrix.mul_one]
      rw [hs1, hs2]
    rw [h1, h2, sub_sub_cancel]
  have hX0_all : ∀ A : Matrix (Fin n) (Fin n) ℂ, δ A = X0 * A - A * X0 := by
    intro A
    conv_lhs => rw [mat_decomp A]
    conv_rhs => rw [mat_decomp A]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, ← Finset.sum_sub_distrib, ← smul_sub, hX0_E]
  let X : Matrix (Fin n) (Fin n) ℂ := ((1 / 2 : ℂ)) • (X0 - star X0)
  refine ⟨X, ?_, ?_⟩
  · simp only [X, star_smul, star_sub, star_star, Complex.star_def]
    have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      rw [map_div₀, map_one, map_ofNat]
    rw [hhalf, ← smul_neg, neg_sub]
  · intro A
    have hst : δ A = (-star X0) * A - A * (-star X0) := by
      have h1 := congrArg star (hX0_all (star A))
      rw [← hstar (star A), star_star] at h1
      simp only [star_sub, star_mul, star_star] at h1
      rw [h1]
      simp [neg_mul, mul_neg, sub_eq_add_neg, add_comm]
    have h2 : (2 : ℂ) • δ A = (X0 - star X0) * A - A * (X0 - star X0) := by
      calc (2 : ℂ) • δ A = δ A + δ A := two_smul ℂ (δ A)
        _ = (X0 * A - A * X0) + ((-star X0) * A - A * (-star X0)) :=
            congrArg₂ (· + ·) (hX0_all A) hst
        _ = (X0 - star X0) * A - A * (X0 - star X0) := by
            simp only [sub_mul, mul_sub, neg_mul, mul_neg, sub_neg_eq_add]
            abel
    calc δ A = (1 / 2 : ℂ) • ((2 : ℂ) • δ A) := by rw [smul_smul]; norm_num
      _ = (1 / 2 : ℂ) • ((X0 - star X0) * A - A * (X0 - star X0)) := by rw [h2]
      _ = (1 / 2 : ℂ) • ((X0 - star X0) * A) - (1 / 2 : ℂ) • (A * (X0 - star X0)) := smul_sub _ _ _
      _ = X * A - A * X := by
          simp only [X, smul_mul_assoc, mul_smul_comm]

private lemma central_eq_scalar {n : ℕ} (hn : 0 < n) (U : Matrix (Fin n) (Fin n) ℂ)
    (hcomm : ∀ A : Matrix (Fin n) (Fin n) ℂ, U * A = A * U) :
    ∃ c : ℂ, U = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  let i0 : Fin n := ⟨0, hn⟩
  refine ⟨U i0 i0, ?_⟩
  ext r s
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte]
    have h4 := congrFun (congrFun (hcomm (unitMat r i0)) r) i0
    simp only [Matrix.mul_apply, unitMat, Matrix.of_apply, and_true, true_and] at h4
    have hl : (∑ j : Fin n, U r j * if j = r then (1 : ℂ) else 0) = U r r := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro j _ hjr; simp [hjr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hr : (∑ j : Fin n, (if j = i0 then (1 : ℂ) else 0) * U j i0) = U i0 i0 := by
      rw [Finset.sum_eq_single i0]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    rw [hl, hr] at h4
    exact h4
  · simp only [hrs, ↓reduceIte]
    have h5 := congrFun (congrFun (hcomm (unitMat s s)) r) s
    simp only [Matrix.mul_apply, unitMat, Matrix.of_apply, and_true] at h5
    have hl : (∑ j : Fin n, U r j * if j = s then (1 : ℂ) else 0) = U r s := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro j _ hjs; simp [hjs]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    have hr : (∑ j : Fin n, (if r = s ∧ j = s then (1 : ℂ) else 0) * U j s) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hrs]
    rw [hl, hr] at h5
    exact h5

private lemma exp_smul_hasDerivAt_entry {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (p q : Fin n) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • Y)) p q)
      ((NormedSpace.exp (t • Y) * Y) p q) t := by
  open scoped Matrix.Norms.Operator in
  exact
    let ev : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => M p q
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hcomp := ev.hasFDerivAt.comp_hasDerivAt t (hasFDerivAt_exp_smul_const ℝ Y t).hasDerivAt
    have hval : ev ((NormedSpace.exp (t • Y) • ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Y) 1) =
        (NormedSpace.exp (t • Y) * Y) p q := by
      simp [ev]; rfl
    hval ▸ hcomp

private lemma exp_smul_continuous_pi {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (fun t : ℝ => NormedSpace.exp (t • Y)) :=
  continuous_pi fun p => continuous_pi fun q =>
    continuous_iff_continuousAt.mpr fun t => (exp_smul_hasDerivAt_entry Y t p q).continuousAt

private lemma exp_real_smul_add {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • Y) =
      NormedSpace.exp (s • Y) * NormedSpace.exp (t • Y) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • Y) (t • Y)
    (by simp [Commute, SemiconjBy, smul_smul, mul_comm])

private lemma exp_skew_star {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℂ} (hY : star Y = -Y) (t : ℝ) :
    star (NormedSpace.exp (t • Y)) = NormedSpace.exp ((-t) • Y) := by
  rw [NormedSpace.star_exp, star_smul, star_trivial, hY, smul_neg, ← neg_smul]

lemma solution_aux :
    ∀ (n : ℕ)
      (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)),
      (∀ A : Matrix (Fin n) (Fin n) ℂ, Continuous fun ζ : Circle => α ζ A) →
      ∃ u : Circle →* Matrix.unitaryGroup (Fin n) ℂ,
        Continuous u ∧
        ∀ (ζ : Circle) (A : Matrix (Fin n) (Fin n) ℂ),
          α ζ A = (u ζ : Matrix (Fin n) (Fin n) ℂ) * A * star (u ζ : Matrix (Fin n) (Fin n) ℂ) := by
  intro n α hcont
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, continuous_const, fun ζ A => Subsingleton.elim _ _⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let φ : ℝ → (Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :=
      fun t => (α (Circle.exp t)).toAlgEquiv.toLinearMap
    have hφ_apply : ∀ (t : ℝ) (A : Matrix (Fin n) (Fin n) ℂ), φ t A = α (Circle.exp t) A :=
      fun _ _ => rfl
    have hφ_add : ∀ s t : ℝ, φ (s + t) = (φ s).comp (φ t) := fun s t => by
      ext A i j
      simp [φ]
    have hφ_zero : φ 0 = LinearMap.id := by
      ext A i j
      simp [φ]
    have hφ_cont : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n),
        Continuous (fun t : ℝ => (φ t A) p q) := fun A p q => by
      have hce : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => M p q) :=
        (continuous_apply q).comp (continuous_apply p)
      exact hce.comp ((hcont A).comp Circle.exp.continuous)
    -- Entrywise averaging operator M_op ε
    let M_op : ℝ → (Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) := fun ε =>
      { toFun := fun A => Matrix.of fun p q => (ε⁻¹ : ℝ) • ∫ s in (0 : ℝ)..ε, (φ s A) p q
        map_add' := fun A B => by
          ext p q
          have ha : IntervalIntegrable (fun s => (φ s A) p q) MeasureTheory.volume 0 ε :=
            (hφ_cont A p q).intervalIntegrable _ _
          have hb : IntervalIntegrable (fun s => (φ s B) p q) MeasureTheory.volume 0 ε :=
            (hφ_cont B p q).intervalIntegrable _ _
          simp only [map_add, Matrix.add_apply, Matrix.of_apply]
          rw [intervalIntegral.integral_add ha hb, smul_add]
        map_smul' := fun c A => by
          ext p q
          simp only [map_smul, Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply]
          rw [intervalIntegral.integral_smul, smul_comm] }
    have hM_tendsto : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n),
        Filter.Tendsto (fun ε : ℝ => (M_op ε A) p q) (nhdsWithin 0 (Set.Ioi 0)) (nhds (A p q)) := by
      intro A p q
      have hderiv := intervalIntegral.integral_hasDerivAt_right
        ((hφ_cont A p q).intervalIntegrable 0 0)
        ((hφ_cont A p q).stronglyMeasurableAtFilter _ _)
        (hφ_cont A p q).continuousAt
      have hslope := hderiv.tendsto_slope_zero_right
      have hφ0 : (φ 0 A) p q = A p q := by rw [hφ_zero]; rfl
      rw [hφ0] at hslope
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (_hε : 0 < ε)
      simp only [M_op, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        intervalIntegral.integral_same, sub_zero, zero_add]
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧ Function.Bijective (M_op ε) := by
      have hbound : ∀ (r s p q : Fin n),
          ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            ‖(M_op ε (unitMat r s) - unitMat r s) p q‖ < 1 / (2 * ((n * n : ℕ) : ℝ)) := by
        intro r s p q
        have hpos : (0 : ℝ) < 1 / (2 * ((n * n : ℕ) : ℝ)) := by positivity
        have hev := (Metric.tendsto_nhds.mp (hM_tendsto (unitMat r s) p q))
          (1 / (2 * ((n * n : ℕ) : ℝ))) hpos
        filter_upwards [hev] with ε hε
        simpa [dist_eq_norm] using hε
      have hall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          0 < ε ∧ ∀ r s p q : Fin n,
            ‖(M_op ε (unitMat r s) - unitMat r s) p q‖ < 1 / (2 * ((n * n : ℕ) : ℝ)) := by
        have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            ∀ r : Fin n, ∀ s : Fin n, ∀ p : Fin n, ∀ q : Fin n,
              ‖(M_op ε (unitMat r s) - unitMat r s) p q‖ < 1 / (2 * ((n * n : ℕ) : ℝ)) := by
          rw [Filter.eventually_all]; intro r
          rw [Filter.eventually_all]; intro s
          rw [Filter.eventually_all]; intro p
          rw [Filter.eventually_all]; intro q
          exact hbound r s p q
        exact Filter.Eventually.and self_mem_nhdsWithin h1
      obtain ⟨ε, hε_pos, hε_small⟩ := hall.exists
      refine ⟨ε, hε_pos, ?_⟩
      have hinj : Function.Injective (M_op ε) := by
        rw [injective_iff_map_eq_zero]
        intro A hA0
        by_contra hAne
        have hex_nz : ∃ p q : Fin n, A p q ≠ 0 := by
          by_contra hall0; push Not at hall0
          exact hAne (Matrix.ext hall0)
        have hne_fin : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
          ⟨(⟨0, hn_pos⟩, ⟨0, hn_pos⟩), Finset.mem_univ _⟩
        obtain ⟨⟨p0, q0⟩, _, hmax⟩ :=
          Finset.exists_max_image (Finset.univ : Finset (Fin n × Fin n))
            (fun pq => ‖A pq.1 pq.2‖) hne_fin
        have hmax_pos : 0 < ‖A p0 q0‖ := by
          obtain ⟨p, q, hpq⟩ := hex_nz
          exact lt_of_lt_of_le (norm_pos_iff.mpr hpq) (hmax (p, q) (Finset.mem_univ _))
        have hdiff_eq : (M_op ε A - A) p0 q0 =
            ∑ r : Fin n, ∑ s : Fin n, A r s * (M_op ε (unitMat r s) - unitMat r s) p0 q0 := by
          conv_lhs => rw [mat_decomp A]
          simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub,
            Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        have hle : ‖(M_op ε A - A) p0 q0‖ ≤ (1 / 2 : ℝ) * ‖A p0 q0‖ := by
          rw [hdiff_eq]
          calc ‖∑ r : Fin n, ∑ s : Fin n, A r s * (M_op ε (unitMat r s) - unitMat r s) p0 q0‖
              ≤ ∑ r : Fin n, ‖∑ s : Fin n, A r s * (M_op ε (unitMat r s) - unitMat r s) p0 q0‖ :=
                norm_sum_le _ _
            _ ≤ ∑ r : Fin n, ∑ s : Fin n, ‖A r s * (M_op ε (unitMat r s) - unitMat r s) p0 q0‖ :=
                Finset.sum_le_sum fun r _ => norm_sum_le _ _
            _ ≤ ∑ _r : Fin n, ∑ _s : Fin n, (‖A p0 q0‖ * (1 / (2 * ((n * n : ℕ) : ℝ)))) := by
                refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
                rw [norm_mul]
                exact mul_le_mul (hmax (r, s) (Finset.mem_univ _)) (hε_small r s p0 q0).le
                  (norm_nonneg _) (norm_nonneg _)
            _ = (1 / 2 : ℝ) * ‖A p0 q0‖ := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
                push_cast
                field_simp
        rw [hA0, zero_sub, Matrix.neg_apply, norm_neg] at hle
        linarith
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    obtain ⟨ε, _hε_pos, hε_bij⟩ := hex_eps
    let Meq : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
      LinearEquiv.ofBijective (M_op ε) hε_bij
    have hφ_M : ∀ (t : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n),
        (φ t (M_op ε A)) p q = (ε⁻¹ : ℝ) • ∫ s in t..(t + ε), (φ s A) p q := by
      intro t A p q
      have hdecomp : M_op ε A = ∑ r : Fin n, ∑ s : Fin n, (M_op ε A r s) • unitMat r s :=
        mat_decomp (M_op ε A)
      have h1 : (φ t (M_op ε A)) p q =
          ∑ r : Fin n, ∑ s : Fin n, ((ε⁻¹ : ℝ) • ∫ u in (0 : ℝ)..ε, (φ u A) r s) *
            (φ t (unitMat r s)) p q := by
        conv_lhs => rw [hdecomp]
        simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          M_op, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      have h2 : ∀ u : ℝ, (φ (u + t) A) p q =
          ∑ r : Fin n, ∑ s : Fin n, (φ u A) r s * (φ t (unitMat r s)) p q := by
        intro u
        have hstep : φ (u + t) A = φ t (φ u A) := by
          rw [add_comm, hφ_add]; rfl
        rw [hstep]
        conv_lhs => rw [mat_decomp (φ u A)]
        simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [h1]
      have hshift : (∫ s in t..(t + ε), (φ s A) p q) = ∫ u in (0 : ℝ)..ε, (φ (u + t) A) p q := by
        have h := intervalIntegral.integral_comp_add_right (fun s => (φ s A) p q) t (a := 0) (b := ε)
        simpa [add_comm] using h.symm
      rw [hshift]
      simp_rw [h2]
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · simp_rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [intervalIntegral.integral_mul_const, Complex.real_smul, Complex.real_smul, mul_assoc]
        · intro s _
          exact ((hφ_cont A r s).mul continuous_const).intervalIntegrable _ _
      · intro r _
        exact (continuous_finsetSum _ fun s _ => (hφ_cont A r s).mul continuous_const).intervalIntegrable _ _
    let δ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
      { toFun := fun B => (ε⁻¹ : ℝ) • (φ ε (Meq.symm B) - Meq.symm B)
        map_add' := fun B₁ B₂ => by
          ext p q
          simp only [map_add, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
            Complex.real_smul]
          ring
        map_smul' := fun c B => by
          simp only [map_smul, RingHom.id_apply, ← smul_sub]
          rw [smul_comm] }
    have hφ_hasDerivAt : ∀ (B : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (p q : Fin n),
        HasDerivAt (fun s : ℝ => (φ s B) p q) ((φ t (δ B)) p q) t := by
      intro B t p q
      let A := Meq.symm B
      have hBA : M_op ε A = B := Meq.apply_symm_apply B
      have hfun : (fun s : ℝ => (φ s B) p q) =
          fun s : ℝ => (ε⁻¹ : ℝ) • ∫ r in s..(s + ε), (φ r A) p q := by
        ext s; rw [← hBA, hφ_M s A p q]
      rw [hfun]
      have hd1 : HasDerivAt (fun s : ℝ => ∫ r in (0 : ℝ)..(s + ε), (φ r A) p q)
          ((φ (t + ε) A) p q) t := by
        have hr := intervalIntegral.integral_hasDerivAt_right
          ((hφ_cont A p q).intervalIntegrable 0 (t + ε))
          ((hφ_cont A p q).stronglyMeasurableAtFilter _ _)
          (hφ_cont A p q).continuousAt
        have hadd : HasDerivAt (fun s : ℝ => s + ε) 1 t := (hasDerivAt_id t).add_const ε
        have hcomp := HasDerivAt.scomp t hr hadd
        simpa [Function.comp_def] using hcomp
      have hd2 : HasDerivAt (fun s : ℝ => ∫ r in (0 : ℝ)..s, (φ r A) p q) ((φ t A) p q) t :=
        intervalIntegral.integral_hasDerivAt_right
          ((hφ_cont A p q).intervalIntegrable 0 t)
          ((hφ_cont A p q).stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
          (hφ_cont A p q).continuousAt
      have hsub_eq : ∀ s : ℝ, (∫ r in s..(s + ε), (φ r A) p q) =
          (∫ r in (0 : ℝ)..(s + ε), (φ r A) p q) - (∫ r in (0 : ℝ)..s, (φ r A) p q) := by
        intro s
        have h := intervalIntegral.integral_add_adjacent_intervals
          ((hφ_cont A p q).intervalIntegrable (μ := MeasureTheory.volume) 0 s)
          ((hφ_cont A p q).intervalIntegrable (μ := MeasureTheory.volume) s (s + ε))
        rw [← h, add_sub_cancel_left]
      simp_rw [hsub_eq]
      have hderiv := (hd1.sub hd2).const_smul (ε⁻¹ : ℝ)
      have hval : (ε⁻¹ : ℝ) • ((φ (t + ε) A) p q - (φ t A) p q) = (φ t (δ B)) p q := by
        have hstep : φ t (δ B) = (ε⁻¹ : ℝ) • (φ (t + ε) A - φ t A) := by
          have hsm : φ t ((ε⁻¹ : ℝ) • (φ ε A - A)) = (ε⁻¹ : ℝ) • φ t (φ ε A - A) :=
            (φ t).map_smul_of_tower (ε⁻¹ : ℝ) _
          change φ t ((ε⁻¹ : ℝ) • (φ ε A - A)) = _
          rw [hsm, map_sub]
          congr 1
          rw [hφ_add]
          rfl
        rw [hstep]
        rfl
      rwa [hval] at hderiv
    have hφ_deriv_comm : ∀ (B : Matrix (Fin n) (Fin n) ℂ) (t : ℝ), φ t (δ B) = δ (φ t B) := by
      intro B t
      ext p q
      have h1 : HasDerivAt (fun s : ℝ => (φ (t + s) B) p q) ((φ t (δ B)) p q) 0 := by
        have hadd : HasDerivAt (fun s : ℝ => t + s) 1 0 := (hasDerivAt_id 0).const_add t
        have h0 := hφ_hasDerivAt B (t + 0) p q
        have hcomp := HasDerivAt.scomp 0 h0 hadd
        simpa [Function.comp_def] using hcomp
      have h2 : HasDerivAt (fun s : ℝ => (φ s (φ t B)) p q) ((δ (φ t B)) p q) 0 := by
        have h := hφ_hasDerivAt (φ t B) 0 p q
        have h0 : φ 0 (δ (φ t B)) = δ (φ t B) := by rw [hφ_zero]; rfl
        rwa [h0] at h
      have heq : (fun s : ℝ => (φ (t + s) B) p q) = fun s : ℝ => (φ s (φ t B)) p q := by
        ext s; rw [add_comm, hφ_add]; rfl
      rw [heq] at h1
      exact h1.unique h2
    have hδ_der : ∀ A B : Matrix (Fin n) (Fin n) ℂ, δ (A * B) = δ A * B + A * δ B := by
      intro A B
      ext p q
      have h1 : HasDerivAt (fun s : ℝ => (φ s (A * B)) p q) ((δ (A * B)) p q) 0 := by
        have h := hφ_hasDerivAt (A * B) 0 p q
        have h0 : φ 0 (δ (A * B)) = δ (A * B) := by rw [hφ_zero]; rfl
        rwa [h0] at h
      have hprod : (fun s : ℝ => (φ s (A * B)) p q) =
          fun s : ℝ => ∑ k : Fin n, (φ s A) p k * (φ s B) k q := by
        ext s
        have hm : φ s (A * B) = φ s A * φ s B := map_mul (α (Circle.exp s)) A B
        rw [hm, Matrix.mul_apply]
      have hterm : ∀ k : Fin n,
          HasDerivAt (fun s : ℝ => (φ s A) p k * (φ s B) k q)
            ((δ A) p k * B k q + A p k * (δ B) k q) 0 := by
        intro k
        have hA := hφ_hasDerivAt A 0 p k
        have hB := hφ_hasDerivAt B 0 k q
        have h0A : φ 0 (δ A) = δ A := by rw [hφ_zero]; rfl
        have h0B : φ 0 (δ B) = δ B := by rw [hφ_zero]; rfl
        have hφ0A : φ 0 A = A := by rw [hφ_zero]; rfl
        have hφ0B : φ 0 B = B := by rw [hφ_zero]; rfl
        rw [h0A] at hA; rw [h0B] at hB
        have hm := hA.mul hB
        rwa [hφ0A, hφ0B] at hm
      have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm k
      rw [hprod] at h1
      have heq := h1.unique h2
      rw [heq, Finset.sum_add_distrib]
      simp [Matrix.add_apply, Matrix.mul_apply]
    have hδ_star : ∀ A : Matrix (Fin n) (Fin n) ℂ, δ (star A) = star (δ A) := by
      intro A
      ext p q
      have h1 : HasDerivAt (fun s : ℝ => (φ s (star A)) p q) ((δ (star A)) p q) 0 := by
        have h := hφ_hasDerivAt (star A) 0 p q
        have h0 : φ 0 (δ (star A)) = δ (star A) := by rw [hφ_zero]; rfl
        rwa [h0] at h
      have hA : HasDerivAt (fun s : ℝ => (φ s A) q p) ((δ A) q p) 0 := by
        have h := hφ_hasDerivAt A 0 q p
        have h0 : φ 0 (δ A) = δ A := by rw [hφ_zero]; rfl
        rwa [h0] at h
      have h2 : HasDerivAt (fun s : ℝ => Complex.conjCLE ((φ s A) q p))
          (Complex.conjCLE ((δ A) q p)) 0 :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hA
      have heq : (fun s : ℝ => (φ s (star A)) p q) = fun s : ℝ => Complex.conjCLE ((φ s A) q p) := by
        ext s
        have hm : φ s (star A) = star (φ s A) := map_star (α (Circle.exp s)) A
        rw [hm]
        rfl
      rw [heq] at h1
      exact h1.unique h2
    obtain ⟨X, hX_skew, hX_der⟩ := deriv_inner_of_derivation hn_pos δ hδ_der hδ_star
    have hconj_X : ∀ (t : ℝ) (A : Matrix (Fin n) (Fin n) ℂ),
        φ t A = NormedSpace.exp (t • X) * A * NormedSpace.exp ((-t) • X) := by
      intro t A
      let g : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s =>
        NormedSpace.exp ((-s) • X) * φ s A * NormedSpace.exp (s • X)
      have hg_deriv : ∀ (s : ℝ) (p q : Fin n), HasDerivAt (fun r : ℝ => g r p q) 0 s := by
        intro s p q
        have hneg_e : ∀ r1 r2 : Fin n,
            HasDerivAt (fun r : ℝ => (NormedSpace.exp ((-r) • X)) r1 r2)
              ((NormedSpace.exp ((-s) • X) * (-X)) r1 r2) s := by
          intro r1 r2
          have h := exp_smul_hasDerivAt_entry (-X) s r1 r2
          have heq : (fun r : ℝ => (NormedSpace.exp (r • (-X))) r1 r2) =
              fun r : ℝ => (NormedSpace.exp ((-r) • X)) r1 r2 := by
            ext r; simp [smul_neg]
          rw [heq] at h
          have hv : NormedSpace.exp (s • (-X)) = NormedSpace.exp ((-s) • X) := by
            congr 1; simp [smul_neg]
          rwa [hv] at h
        have hpos_e : ∀ r1 r2 : Fin n,
            HasDerivAt (fun r : ℝ => (NormedSpace.exp (r • X)) r1 r2)
              ((NormedSpace.exp (s • X) * X) r1 r2) s :=
          fun r1 r2 => exp_smul_hasDerivAt_entry X s r1 r2
        have hφ_e : ∀ r1 r2 : Fin n,
            HasDerivAt (fun r : ℝ => (φ r A) r1 r2) ((X * φ s A - φ s A * X) r1 r2) s := by
          intro r1 r2
          have h := hφ_hasDerivAt A s r1 r2
          rwa [hφ_deriv_comm A s, hX_der (φ s A)] at h
        have hg_eq : (fun r : ℝ => g r p q) =
            fun r : ℝ => ∑ k : Fin n, ∑ l : Fin n,
              (NormedSpace.exp ((-r) • X)) p k * (φ r A) k l * (NormedSpace.exp (r • X)) l q := by
          ext r
          simp only [g, Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [hg_eq]
        have hd_sum : HasDerivAt
            (fun r : ℝ => ∑ k : Fin n, ∑ l : Fin n,
              (NormedSpace.exp ((-r) • X)) p k * (φ r A) k l * (NormedSpace.exp (r • X)) l q)
            (∑ k : Fin n, ∑ l : Fin n,
              (((NormedSpace.exp ((-s) • X) * (-X)) p k * (φ s A) k l +
                (NormedSpace.exp ((-s) • X)) p k * (X * φ s A - φ s A * X) k l) *
                (NormedSpace.exp (s • X)) l q +
               (NormedSpace.exp ((-s) • X)) p k * (φ s A) k l *
                (NormedSpace.exp (s • X) * X) l q)) s := by
          refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => ?_
          exact ((hneg_e p k).mul (hφ_e k l)).mul (hpos_e l q)
        have hval : (∑ k : Fin n, ∑ l : Fin n,
              (((NormedSpace.exp ((-s) • X) * (-X)) p k * (φ s A) k l +
                (NormedSpace.exp ((-s) • X)) p k * (X * φ s A - φ s A * X) k l) *
                (NormedSpace.exp (s • X)) l q +
               (NormedSpace.exp ((-s) • X)) p k * (φ s A) k l *
                (NormedSpace.exp (s • X) * X) l q)) = 0 := by
          have hsum3 : ∀ M1 M2 M3 : Matrix (Fin n) (Fin n) ℂ,
              (∑ k : Fin n, ∑ l : Fin n, M1 p k * M2 k l * M3 l q) = (M1 * M2 * M3) p q := by
            intro M1 M2 M3
            simp only [Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
          have hmat : ((NormedSpace.exp ((-s) • X) * (-X)) * φ s A +
              NormedSpace.exp ((-s) • X) * (X * φ s A - φ s A * X)) * NormedSpace.exp (s • X) +
              NormedSpace.exp ((-s) • X) * φ s A * (NormedSpace.exp (s • X) * X) = 0 := by
            have hcomm_pos : NormedSpace.exp (s • X) * X = X * NormedSpace.exp (s • X) := by
              have hc : Commute (s • X) X := by simp [Commute, SemiconjBy]
              exact hc.exp_left
            rw [hcomm_pos]
            simp only [mul_neg, neg_mul, mul_sub, sub_mul, add_mul, Matrix.mul_assoc]
            abel
          simp only [add_mul, Finset.sum_add_distrib, hsum3]
          have hmat_pq := congrFun (congrFun hmat p) q
          simpa [Matrix.add_apply, add_mul] using hmat_pq
        rwa [hval] at hd_sum
      have hg_const : g t = g 0 := by
        ext p q
        exact is_const_of_deriv_eq_zero (fun s => (hg_deriv s p q).differentiableAt)
          (fun s => (hg_deriv s p q).deriv) t 0
      have hg0 : g 0 = A := by
        simp only [g, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one]
        rw [hφ_zero]; rfl
      rw [hg0] at hg_const
      calc φ t A
          = (NormedSpace.exp (t • X) * NormedSpace.exp ((-t) • X)) *
              φ t A *
              (NormedSpace.exp (t • X) * NormedSpace.exp ((-t) • X)) := by
            rw [← exp_real_smul_add, add_neg_cancel, zero_smul, NormedSpace.exp_zero,
              Matrix.one_mul, Matrix.mul_one]
        _ = NormedSpace.exp (t • X) * g t * NormedSpace.exp ((-t) • X) := by
            simp only [g, Matrix.mul_assoc]
        _ = NormedSpace.exp (t • X) * A * NormedSpace.exp ((-t) • X) := by
            rw [hg_const]
    have hV2pi_comm : ∀ A : Matrix (Fin n) (Fin n) ℂ,
        NormedSpace.exp ((2 * Real.pi) • X) * A =
          A * NormedSpace.exp ((2 * Real.pi) • X) := by
      intro A
      have h2pi : φ (2 * Real.pi) A = A := by simp [φ]
      have hc := hconj_X (2 * Real.pi) A
      rw [h2pi] at hc
      calc NormedSpace.exp ((2 * Real.pi) • X) * A
          = NormedSpace.exp ((2 * Real.pi) • X) * A *
              (NormedSpace.exp ((-(2 * Real.pi)) • X) *
               NormedSpace.exp ((2 * Real.pi) • X)) := by
            rw [← exp_real_smul_add, neg_add_cancel, zero_smul, NormedSpace.exp_zero, Matrix.mul_one]
        _ = (NormedSpace.exp ((2 * Real.pi) • X) * A *
              NormedSpace.exp ((-(2 * Real.pi)) • X)) *
              NormedSpace.exp ((2 * Real.pi) • X) := by
            simp only [Matrix.mul_assoc]
        _ = A * NormedSpace.exp ((2 * Real.pi) • X) := by rw [← hc]
    obtain ⟨lam, hlam⟩ := central_eq_scalar hn_pos _ hV2pi_comm
    have hlam_unit : ‖lam‖ = 1 := by
      have hu : star (NormedSpace.exp ((2 * Real.pi) • X)) *
          NormedSpace.exp ((2 * Real.pi) • X) = 1 := by
        rw [exp_skew_star hX_skew, ← exp_real_smul_add, neg_add_cancel, zero_smul,
          NormedSpace.exp_zero]
      rw [hlam, star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul] at hu
      have h00 := congrFun (congrFun hu ⟨0, hn_pos⟩) ⟨0, hn_pos⟩
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.star_def] at h00
      have hsq : ‖lam‖ ^ 2 = 1 := by
        have h := congrArg Complex.re h00
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
          ← Complex.sq_norm] at h
        exact h
      nlinarith [norm_nonneg lam]
    let θ : ℝ := Complex.arg lam
    have hlam_exp : Complex.exp (Complex.I * (θ : ℂ)) = lam := by
      have h := Complex.norm_mul_exp_arg_mul_I lam
      rw [hlam_unit, Complex.ofReal_one, one_mul, mul_comm] at h
      exact h
    let c : ℂ := Complex.I * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ)
    let Y : Matrix (Fin n) (Fin n) ℂ := X - c • (1 : Matrix (Fin n) (Fin n) ℂ)
    have hc_star : starRingEnd ℂ c = -c := by
      simp only [c, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hY_skew : star Y = -Y := by
      simp only [Y, star_sub, star_smul, star_one, Complex.star_def, hX_skew, hc_star, neg_smul,
        sub_neg_eq_add]
      abel
    have hXY_comm : ∀ t : ℝ, Commute (t • X) ((-(t : ℂ) * c) • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
      fun t => by
        simp only [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
        exact (smul_comm t (-(t : ℂ) * c) X).symm
    have hU_eq : ∀ t : ℝ,
        NormedSpace.exp (t • Y) =
          Complex.exp (-(t : ℂ) * c) • NormedSpace.exp (t • X) := by
      intro t
      have htY : t • Y = t • X + (-(t : ℂ) * c) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        simp only [Y, sub_eq_add_neg, neg_mul, neg_smul, smul_add, smul_neg]
        congr 1
        ext i j
        simp [Complex.real_smul, mul_assoc]
      rw [htY, Matrix.exp_add_of_commute _ _ (hXY_comm t)]
      have hexp1 : NormedSpace.exp ((-(t : ℂ) * c) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
          Complex.exp (-(t : ℂ) * c) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        have hdiag : (-(t : ℂ) * c) • (1 : Matrix (Fin n) (Fin n) ℂ) =
            Matrix.diagonal (fun _ : Fin n => -(t : ℂ) * c) := by
          ext i j; simp [Matrix.diagonal, Matrix.one_apply]
        rw [hdiag, Matrix.exp_diagonal]
        ext i j
        simp [Matrix.diagonal, Matrix.one_apply, Complex.exp_eq_exp_ℂ]
      rw [hexp1, Matrix.mul_smul, Matrix.mul_one]
    have hU_2pi : NormedSpace.exp ((2 * Real.pi) • Y) = 1 := by
      rw [hU_eq, hlam, smul_smul]
      have harg : -((2 * Real.pi : ℝ) : ℂ) * c = -(Complex.I * (θ : ℂ)) := by
        simp only [c]
        have hne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
        field_simp
      rw [harg, ← hlam_exp, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
    let U : ℝ → Matrix.unitaryGroup (Fin n) ℂ := fun t =>
      ⟨NormedSpace.exp (t • Y), by
        rw [Matrix.mem_unitaryGroup_iff']
        rw [exp_skew_star hY_skew, ← exp_real_smul_add, neg_add_cancel, zero_smul,
          NormedSpace.exp_zero]⟩
    have hU_add : ∀ s t : ℝ, U (s + t) = U s * U t := fun s t => by
      apply Subtype.ext
      exact exp_real_smul_add Y s t
    have hU_zero : U 0 = 1 := by
      apply Subtype.ext
      simp [U]
    have hU_2pi' : U (2 * Real.pi) = 1 := Subtype.ext hU_2pi
    have hU_per : ∀ (t : ℝ) (k : ℤ), U (t + k * (2 * Real.pi)) = U t := by
      intro t k
      have hmul : U (k * (2 * Real.pi)) = 1 := by
        let hom : Multiplicative ℝ →* Matrix.unitaryGroup (Fin n) ℂ :=
          { toFun := fun x => U (Multiplicative.toAdd x)
            map_one' := hU_zero
            map_mul' := fun x y => hU_add _ _ }
        have h1 : hom (Multiplicative.ofAdd (k • (2 * Real.pi))) = 1 := by
          rw [ofAdd_zsmul, map_zpow]
          change (U (2 * Real.pi)) ^ k = 1
          rw [hU_2pi', one_zpow]
        simpa [hom, zsmul_eq_mul] using h1
      rw [hU_add, hmul, mul_one]
    have hU_conj : ∀ (t : ℝ) (A : Matrix (Fin n) (Fin n) ℂ),
        φ t A = (U t : Matrix (Fin n) (Fin n) ℂ) * A * star (U t : Matrix (Fin n) (Fin n) ℂ) := by
      intro t A
      rw [hconj_X t A]
      change NormedSpace.exp (t • X) * A * NormedSpace.exp ((-t) • X) =
        NormedSpace.exp (t • Y) * A * star (NormedSpace.exp (t • Y))
      rw [exp_skew_star hY_skew, hU_eq t, hU_eq (-t)]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_neg, neg_neg,
        ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_smul]
    have hu_exp : ∀ t : ℝ, U (Complex.arg (Circle.exp t : ℂ)) = U t := by
      intro t
      have hexp : Complex.exp (Complex.arg (Circle.exp t : ℂ) * Complex.I) =
          Complex.exp ((t : ℂ) * Complex.I) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I (Circle.exp t : ℂ)
        simp only [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
        rw [h1]
        rfl
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have hreal : Complex.arg (Circle.exp t : ℂ) = t + k * (2 * Real.pi) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have h2 : (Complex.arg (Circle.exp t : ℂ) : ℂ) = (t : ℂ) + (k : ℂ) * (2 * Real.pi) := by
          apply mul_right_cancel₀ hI
          linear_combination hk
        exact_mod_cast h2
      rw [hreal, hU_per]
    let u_fun : Circle → Matrix.unitaryGroup (Fin n) ℂ := fun ζ => U (Complex.arg (ζ : ℂ))
    have hu_mul : ∀ ζ₁ ζ₂ : Circle, u_fun (ζ₁ * ζ₂) = u_fun ζ₁ * u_fun ζ₂ := by
      intro ζ₁ ζ₂
      obtain ⟨t₁, rfl⟩ := Circle.exp_surjective ζ₁
      obtain ⟨t₂, rfl⟩ := Circle.exp_surjective ζ₂
      rw [← circle_exp_mul]
      simp only [u_fun, hu_exp, hU_add]
    have hu_one : u_fun 1 = 1 := by
      rw [← Circle.exp_zero]
      simp only [u_fun, hu_exp, hU_zero]
    let u : Circle →* Matrix.unitaryGroup (Fin n) ℂ :=
      { toFun := u_fun
        map_one' := hu_one
        map_mul' := hu_mul }
    have hU_cont : Continuous U :=
      Continuous.subtype_mk (exp_smul_continuous_pi Y) _
    have hu_cont : Continuous u := by
      apply continuous_of_continuousAt_one u
      have harg_cont : ContinuousAt (fun ζ : Circle => Complex.arg (ζ : ℂ)) 1 :=
        (Complex.continuousAt_arg (by simp [Complex.mem_slitPlane_iff])).comp
          continuous_subtype_val.continuousAt
      exact hU_cont.continuousAt.comp harg_cont
    refine ⟨u, hu_cont, fun ζ A => ?_⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
    have hu_t : u (Circle.exp t) = U t := hu_exp t
    rw [hu_t, ← hφ_apply t A]
    exact hU_conj t A

end OMA.S_mo_136770

theorem OMA.solution : type_of% @OMA.S_mo_136770.main := OMA.S_mo_136770.solution_aux
