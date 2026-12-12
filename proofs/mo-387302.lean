import OMAStatements.S_mo_387302

/-!
# A superlogarithmic triangular solution

Source: https://mathoverflow.net/questions/387302
Credit: @tharunekam

A dyadic family of unit lower triangular matrices has a linearly growing
symmetric Rayleigh quotient and controlled skew part after whitening.
Its third tensor power makes the growth superlogarithmic in dimension.
Factoring the whitened transpose pair with a shared diagonal and coupling
its two channels gives a real skew contraction. The triangular solution
has a compression containing the ratio of the two lower factors.
-/

noncomputable section

namespace MO387302

open Matrix

/-- A positive definite real matrix can be reduced to the identity by an
invertible lower triangular congruence, in the original coordinate order. -/
theorem exists_lower_whitening {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ,
      T.IsLowerTriangular ∧ IsUnit T ∧ T * G * T.transpose = 1 := by
  classical
  let V := LDL.lowerInv hG
  let piv := LDL.diagEntries hG
  have hV : IsUnit V := isUnit_of_invertible V
  have hconj : diagonal piv = V * G * V.conjTranspose := LDL.diag_eq_lowerInv_conj hG
  have hpos : ∀ i, 0 < piv i :=
    posDef_diagonal_iff.mp (hconj ▸ hG.mul_mul_conjTranspose_same
      (vecMul_injective_of_isUnit hV))
  let d : Fin n → ℝ := fun i ↦ (Real.sqrt (piv i))⁻¹
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal d
  have hd : ∀ i, d i ≠ 0 := fun i ↦ inv_ne_zero (Real.sqrt_pos.mpr (hpos i)).ne'
  have hD : IsUnit D := by
    rw [isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i
  refine ⟨D * V, ?_, hD.mul hV, ?_⟩
  · intro i j hij
    simp only [D, diagonal_mul]
    exact mul_eq_zero_of_right _ (LDL.lowerInv_triangular hG hij)
  · have flip : V.transpose = V.conjTranspose := by ext; rfl
    rw [Matrix.transpose_mul, flip, show D.transpose = D from Matrix.diagonal_transpose _]
    calc
      D * V * G * (V.conjTranspose * D) = D * (V * G * V.conjTranspose) * D := by
        simp only [Matrix.mul_assoc]
      _ = D * diagonal piv * D := by rw [← hconj]
      _ = 1 := by
        rw [show D = diagonal d from rfl, diagonal_mul_diagonal, diagonal_mul_diagonal,
          ← Matrix.diagonal_one]
        congr 1
        funext i
        dsimp [d]
        have h := Real.sq_sqrt (hpos i).le
        have hn := (Real.sqrt_pos.mpr (hpos i)).ne'
        field_simp
        nlinarith

end MO387302

namespace MO387302.Dyadic

open Matrix
open scoped MatrixOrder

variable {ι : Type*}
abbrev Mat (α : Type*) := Matrix α α ℝ

def dup (A : Mat ι) : Mat (ι ⊕ ι) := fromBlocks A 0 0 A
def nextP (P : Mat ι) : Mat (ι ⊕ ι) :=
  (1/2 : ℝ) • fromBlocks P P P P
def nextT (P T : Mat ι) : Mat (ι ⊕ ι) := fromBlocks T 0 P T
def update (P : Mat ι) : Mat (ι ⊕ ι) :=
  (1/2 : ℝ) • fromBlocks P P (-P) (-P)
def nextD (P D : Mat ι) : Mat (ι ⊕ ι) := dup D + update P

theorem dup_add (A B : Mat ι) : dup (A+B) = dup A + dup B := by
  simp [dup,fromBlocks_add]
theorem dup_neg (A : Mat ι) : dup (-A) = -dup A := by simp [dup, fromBlocks_neg]
theorem dup_sub (A B : Mat ι) : dup (A-B) = dup A - dup B := by
  simp [sub_eq_add_neg, dup_add,dup_neg]
theorem dup_one [DecidableEq ι] : dup (1 : Mat ι) = 1 := fromBlocks_one
theorem dup_smul (r : ℝ) (A : Mat ι) : dup (r • A) = r • dup A := by
  simp [dup, fromBlocks_smul]
theorem dup_mul [Fintype ι] (A B : Mat ι) : dup (A*B) = dup A * dup B := by
  simp [dup,fromBlocks_multiply]
theorem dup_transpose (A : Mat ι) : (dup A).transpose = dup A.transpose := by
  simp [dup, fromBlocks_transpose]

theorem dup_nonneg [Fintype ι] [DecidableEq ι] {A : Mat ι} (h : 0 ≤ A) : 0 ≤ dup A := by
  obtain ⟨X,hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  have hf (Y : Mat ι) : star Y = Y.transpose := by ext; rfl
  have hf' (Y : Mat (ι ⊕ ι)) : star Y = Y.transpose := by ext; rfl
  rw [hX, hf, dup_mul, ← dup_transpose, ← hf']
  exact star_mul_self_nonneg _

theorem dup_mono [Fintype ι] [DecidableEq ι] {A B : Mat ι} (h : A ≤ B) : dup A ≤ dup B := by
  rw [← sub_nonneg, ← dup_sub]
  exact dup_nonneg (sub_nonneg.mpr h)

theorem nextP_symm {P : Mat ι} (hP : P.transpose = P) :
    (nextP P).transpose = nextP P := by
  simp [nextP, fromBlocks_transpose, hP]

theorem nextP_idem [Fintype ι] {P : Mat ι} (hP : P * P = P) :
    nextP P * nextP P = nextP P := by
  simp only [nextP, Matrix.smul_mul, Matrix.mul_smul, fromBlocks_multiply, hP,
    fromBlocks_smul]
  congr 1 <;> module

theorem nextP_mul_D [Fintype ι] {P D : Mat ι} (hD : P * D = 0) :
    nextP P * nextD P D = 0 := by
  simp only [nextD, mul_add, nextP, dup, update, Matrix.smul_mul, Matrix.mul_smul,
    fromBlocks_multiply, hD, Matrix.mul_zero, add_zero, Matrix.mul_neg,
    add_neg_cancel, fromBlocks_zero, smul_zero]

theorem gram_update [Fintype ι] {P : Mat ι} (hS : P.transpose = P) (hP : P * P = P) :
    (update P).transpose * update P = nextP P := by
  simp only [update, nextP, transpose_smul, fromBlocks_transpose, transpose_neg, hS,
    Matrix.smul_mul, Matrix.mul_smul, fromBlocks_multiply, hP, neg_mul_neg, fromBlocks_smul]
  congr 1 <;> module

theorem gram_step [Fintype ι] {P D : Mat ι} (hS : P.transpose = P) (hP : P * P = P)
    (hD : P*D = 0) : (nextD P D).transpose * nextD P D =
      dup (D.transpose * D) + nextP P := by
  have hD' : D.transpose * P = 0 := by
    simpa [transpose_mul,hS] using congrArg Matrix.transpose hD
  have hx : (dup D).transpose * update P = 0 := by
    simp [dup, update, fromBlocks_multiply, fromBlocks_transpose, hD']
  have hy : (update P).transpose * dup D = 0 := by
    simpa [transpose_mul] using congrArg Matrix.transpose hx
  rw [nextD, transpose_add, add_mul, mul_add, mul_add, hx, hy, add_zero, zero_add,
    gram_update hS hP, dup_transpose, ← dup_mul]

theorem skew_step {P T D : Mat ι} (hS : P.transpose = P)
    (h : T - T.transpose = D.transpose - D) :
    nextT P T - (nextT P T).transpose = (nextD P D).transpose - nextD P D := by
  simp only [nextT, nextD, dup, update, transpose_add, transpose_smul,
    fromBlocks_transpose, transpose_zero, transpose_neg, hS, fromBlocks_smul,
    sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero, add_zero, zero_add]
  have hh : T + -T.transpose = D.transpose + -D := h
  congr 1 <;> first | (linear_combination (norm := module) hh) | module

theorem symm_step [DecidableEq ι] {P T : Mat ι} (hS : P.transpose = P) :
    nextT P T + (nextT P T).transpose + 1 - nextP P =
      dup (T + T.transpose + 1 - P) + nextP P := by
  rw [← dup_one]
  simp only [nextT, nextP, dup, fromBlocks_transpose, hS, transpose_zero,
    fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
    zero_add, add_zero]
  congr 1 <;> module

theorem eigen_step [Fintype ι] {P T : Mat ι} (a : ℝ) (hS : P.transpose = P) (hP : P*P = P)
    (hT : (T+T.transpose)*P = a • P) :
    (nextT P T + (nextT P T).transpose) * nextP P = (a+1) • nextP P := by
  simp only [nextT, nextP, fromBlocks_transpose, hS, transpose_zero, fromBlocks_add,
    zero_add, add_zero, Matrix.mul_smul, fromBlocks_multiply, hP, hT, fromBlocks_smul]
  congr 1 <;> module

end MO387302.Dyadic

namespace MO387302.Dyadic

open Matrix
open scoped MatrixOrder

def Bits : ℕ → Type
  | 0 => Fin 1
  | m+1 => Bits m ⊕ Bits m

instance bitsFintype : (m : ℕ) → Fintype (Bits m)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | m+1 => by
    letI := bitsFintype m
    exact inferInstanceAs (Fintype (Bits m ⊕ Bits m))

instance bitsDecidableEq : (m : ℕ) → DecidableEq (Bits m)
  | 0 => inferInstanceAs (DecidableEq (Fin 1))
  | m+1 => by
    letI := bitsDecidableEq m
    exact inferInstanceAs (DecidableEq (Bits m ⊕ Bits m))

def encode : (m : ℕ) → Bits m ≃ Fin (2^m)
  | 0 => Equiv.refl _
  | m+1 => ((Equiv.sumCongr (encode m) (encode m)).trans finSumFinEquiv).trans
      (finCongr (by rw [pow_succ]; omega))

theorem encode_left (m : ℕ) (i : Bits m) :
    ((encode (m+1) (Sum.inl i) : Fin (2^(m+1))) : ℕ) = (encode m i : ℕ) := by
  rfl

theorem encode_right (m : ℕ) (i : Bits m) :
    ((encode (m+1) (Sum.inr i) : Fin (2^(m+1))) : ℕ) = 2^m + (encode m i : ℕ) := by
  rfl

noncomputable def proj : (m : ℕ) → Mat (Bits m)
  | 0 => 1
  | m+1 => nextP (proj m)

noncomputable def lower : (m : ℕ) → Mat (Bits m)
  | 0 => 0
  | m+1 => nextT (proj m) (lower m)

noncomputable def aux : (m : ℕ) → Mat (Bits m)
  | 0 => 0
  | m+1 => nextD (proj m) (aux m)

theorem proj_symm : ∀ m, (proj m).transpose = proj m
  | 0 => transpose_one
  | m+1 => nextP_symm (proj_symm m)

theorem proj_idem : ∀ m, proj m * proj m = proj m
  | 0 => one_mul _
  | m+1 => nextP_idem (proj_idem m)

theorem proj_nonneg (m : ℕ) : 0 ≤ proj m := by
  have h : star (proj m) = proj m := (show star _ = (proj m).transpose by rfl).trans (proj_symm m)
  simpa only [h,proj_idem] using star_mul_self_nonneg (proj m)

theorem proj_le_one (m : ℕ) : proj m ≤ 1 := by
  have h : star (proj m) = proj m := (show star _ = (proj m).transpose by rfl).trans (proj_symm m)
  have hh := star_mul_self_nonneg (1-proj m)
  simpa only [star_sub,star_one,h,sub_mul,mul_sub,one_mul,mul_one,proj_idem,
    sub_self,sub_zero,sub_nonneg] using hh

theorem proj_mul_aux : ∀ m, proj m * aux m = 0
  | 0 => mul_zero _
  | m+1 => nextP_mul_D (proj_mul_aux m)

theorem gram_le : ∀ m, (aux m).transpose * aux m ≤ (m : ℝ) • (1 : Mat (Bits m))
  | 0 => by simp [aux]
  | m+1 => by
    change (nextD (proj m) (aux m)).transpose * nextD (proj m) (aux m) ≤ _
    rw [gram_step (proj_symm m) (proj_idem m) (proj_mul_aux m)]
    have h := add_le_add (dup_mono (gram_le m)) (proj_le_one (m+1))
    rw [show proj (m+1) = nextP (proj m) from rfl] at h
    simp only [dup_smul, dup_one] at h
    rw [Nat.cast_succ,add_smul,one_smul]
    exact h

theorem skew_gram : ∀ m, lower m - (lower m).transpose = (aux m).transpose - aux m
  | 0 => by simp [lower,aux]
  | m+1 => skew_step (proj_symm m) (skew_gram m)

theorem symm_lower : ∀ m, 0 ≤ lower m + (lower m).transpose + 1 - proj m
  | 0 => by simp [lower,proj]
  | m+1 => by
    change 0 ≤ nextT (proj m) (lower m) + (nextT (proj m) (lower m)).transpose + 1 - nextP (proj m)
    rw [symm_step (proj_symm m)]
    exact add_nonneg (dup_nonneg (symm_lower m)) (proj_nonneg (m+1))

theorem proj_eigen : ∀ m, (lower m + (lower m).transpose) * proj m = (m : ℝ) • proj m
  | 0 => by simp [lower]
  | m+1 => by
    change (nextT (proj m) (lower m) + (nextT (proj m) (lower m)).transpose) * nextP (proj m) = _ • nextP (proj m)
    rw [Nat.cast_succ]
    exact eigen_step (m : ℝ) (proj_symm m) (proj_idem m) (proj_eigen m)

theorem proj_entries (m : ℕ) : ∀ i j : Bits m, proj m i j = (2 : ℝ)⁻¹ ^ m := by
  induction m with
  | zero =>
    intro i j
    change Fin 1 at i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    change (1 : Mat (Fin 1)) i i = (2 : ℝ)⁻¹ ^ 0
    simp
  | succ m ih =>
    intro i j
    change Bits m ⊕ Bits m at i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [proj, nextP, Matrix.fromBlocks, ih, pow_succ, mul_comm]

theorem strictly_lower (m : ℕ) : ∀ i j : Bits m, encode m i ≤ encode m j → lower m i j = 0 := by
  induction m with
  | zero => exact fun _ _ _ ↦ rfl
  | succ m ih =>
    intro i j h
    change Bits m ⊕ Bits m at i j
    rcases i with i|i <;> rcases j with j|j
    · exact ih i j h
    · rfl
    · have hh : (encode (m+1) (.inr i) : ℕ) ≤ (encode (m+1) (.inl j) : ℕ) := h
      rw [encode_right,encode_left] at hh
      have := (encode m j).isLt
      omega
    · have hh : (encode (m+1) (.inr i) : ℕ) ≤ (encode (m+1) (.inr j) : ℕ) := h
      rw [encode_right,encode_right] at hh
      exact ih i j (Nat.le_of_add_le_add_left hh)

end MO387302.Dyadic

namespace MO387302.Dyadic

open Matrix
open scoped MatrixOrder

noncomputable def ren (m : ℕ) := reindexAlgEquiv ℝ ℝ (encode m)

theorem ren_transpose (m : ℕ) (A : Mat (Bits m)) :
    ren m A.transpose = (ren m A).transpose := rfl

theorem ren_mono (m : ℕ) {A B : Mat (Bits m)} (h : A ≤ B) :
    ren m A ≤ ren m B := by
  rw [Matrix.le_iff, ← map_sub]
  exact (Matrix.le_iff.mp h).submatrix (encode m).symm

/-- Fin-indexed invariants used by the analytic construction. -/
structure Data (m : ℕ) where
  T : Mat (Fin (2^m))
  D : Mat (Fin (2^m))
  P : Mat (Fin (2^m))
  strict : ∀ i j, i ≤ j → T i j = 0
  gram : D.transpose * D ≤ (m : ℝ) • 1
  sym : -(1 : Mat (Fin (2^m))) ≤ T + T.transpose
  skew : T - T.transpose = D.transpose - D
  eigen : (T + T.transpose) * P = (m : ℝ) • P
  positive_entry : ∀ i j, 0 < P i j

noncomputable def finData (m : ℕ) : Data m where
  T := ren m (lower m)
  D := ren m (aux m)
  P := ren m (proj m)
  strict := by
    intro i j hij
    apply strictly_lower m ((encode m).symm i) ((encode m).symm j)
    simpa
  gram := by
    simpa only [map_mul, ren_transpose, map_smul, map_one] using ren_mono m (gram_le m)
  sym := by
    have hh := add_nonneg (symm_lower m) (proj_nonneg m)
    rw [sub_add_cancel] at hh
    have hl : -(1 : Mat (Bits m)) ≤ lower m + (lower m).transpose := by
      rw [neg_le_iff_add_nonneg]
      simpa only [add_comm,add_left_comm,add_assoc] using hh
    simpa [ren_transpose] using ren_mono m hl
  skew := by
    simpa only [map_sub, ren_transpose] using congrArg (ren m) (skew_gram m)
  eigen := by
    simpa only [map_mul,map_add,ren_transpose,map_smul] using congrArg (ren m) (proj_eigen m)
  positive_entry := by
    intro i j
    change 0 < proj m ((encode m).symm i) ((encode m).symm j)
    rw [proj_entries]
    positivity

end MO387302.Dyadic

namespace MO387302

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem realStar {ι : Type*} (X : Matrix ι ι ℝ) : star X = X.transpose := rfl

theorem norm_transp {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) :
    ‖X.transpose‖ = ‖X‖ := by rw [← realStar, norm_star]

theorem norm_of_gram_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (X : Matrix ι ι ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hg : X.transpose * X ≤ a^2 • 1) : ‖X‖ ≤ a := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ ha
  intro x
  let f := WithLp.ofLp x
  have quad := (Matrix.le_iff.mp hg).dotProduct_mulVec_nonneg f
  have ht : f ⬝ᵥ ((X.transpose*X)*ᵥ f) = (X*ᵥ f) ⬝ᵥ (X*ᵥ f) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hstar : star f = f := by ext; rfl
  rw [hstar,sub_mulVec,dotProduct_sub,ht,smul_mulVec,one_mulVec,dotProduct_smul,
    smul_eq_mul] at quad
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM]
  simpa only [dotProduct, Real.norm_eq_abs,sq_abs, ← sq, sub_nonneg, f] using quad

theorem congr_mono {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ)
    {A B : Matrix ι ι ℝ} (h : A ≤ B) :
    X*A*X.transpose ≤ X*B*X.transpose := by
  rw [Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (Matrix.le_iff.mp h).mul_mul_conjTranspose_same X

theorem whiten_small_skew {n : ℕ} [NeZero n] {H K : Matrix (Fin n) (Fin n) ℝ}
    (hH : (63/64 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ H)
    (hK : ‖K‖ ≤ 1/32) :
    H.PosDef ∧ ∃ S : Matrix (Fin n) (Fin n) ℝ,
      IsUnit S ∧ S*H*S.transpose = 1 ∧ ‖S*K*S.transpose‖ ≤ 1/31 := by
  have hp : ((63/64 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    PosDef.one.smul (by norm_num)
  have hpd := hp.add_posSemidef (Matrix.le_iff.mp hH)
  rw [add_sub_cancel] at hpd
  obtain ⟨S, _, hu, hw⟩ := exists_lower_whitening hpd
  refine ⟨hpd,S,hu,hw,?_⟩
  have hs := congr_mono S hH
  rw [hw,Matrix.mul_smul,mul_one,Matrix.smul_mul,← realStar] at hs
  have hs' : S*star S ≤ (64/63 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have h := ((Matrix.le_iff.mp hs).smul (by norm_num : (0:ℝ) ≤ 64/63)).nonneg
    rw [smul_sub,smul_smul] at h
    norm_num at h
    exact h
  have hh := norm_of_gram_bound S.transpose (Real.sqrt (64/63)) (Real.sqrt_nonneg _) (by
    rw [transpose_transpose,Real.sq_sqrt (by norm_num)]
    exact hs')
  rw [norm_transp] at hh
  have hn := sq_le_sq₀ (norm_nonneg S) (Real.sqrt_nonneg _) |>.mpr hh
  rw [Real.sq_sqrt (by norm_num)] at hn
  calc
    ‖S*K*S.transpose‖ ≤ ‖S*K‖ * ‖S.transpose‖ := norm_mul_le _ _
    _ ≤ (‖S‖ * ‖K‖) * ‖S‖ := by
      rw [norm_transp]
      exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (‖S‖ * (1/32)) * ‖S‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (norm_nonneg _)) (norm_nonneg _)
    _ ≤ 1/31 := by nlinarith

end MO387302

namespace MO387302.Dyadic

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- A real strictly triangular perturbation of the identity whose symmetric
part has large Rayleigh quotient and whose whitened skew part has small norm. -/
theorem exists_seed (k : ℕ) (hk : 1 ≤ k) :
    let n := 2 ^ (k^2)
    ∃ C : Mat (Fin n), C.IsLowerTriangular ∧ (∀ i, C i i = 1) ∧
      ((1/2 : ℝ) • (C+C.transpose)).PosDef ∧
      (∃ S : Mat (Fin n), IsUnit S ∧ S*((1/2 : ℝ) • (C+C.transpose))*S.transpose = 1 ∧
        ‖S*((1/2 : ℝ) • (C-C.transpose))*S.transpose‖ ≤ 1/31) ∧
      ∃ x : Fin n → ℝ, x ≠ 0 ∧
        (1+(k:ℝ)/64) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (C *ᵥ x) := by
  let n := 2 ^ (k^2)
  have : NeZero n := ⟨by dsimp [n]; positivity⟩
  let A := finData (k^2)
  let t : ℝ := 1 / (32 * k)
  let C : Mat (Fin n) := 1 + t • A.T
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht2 : 0 ≤ 1/64 - t/2 := by
    dsimp [t]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 32*k)).mpr
    linarith
  have hs : (1/2 : ℝ) • (C+C.transpose) = 1+(t/2) • (A.T+A.T.transpose) := by
    simp only [C,transpose_add,transpose_one,transpose_smul]
    module
  have hv : (1/2 : ℝ) • (C-C.transpose) = (t/2) • (A.D.transpose-A.D) := by
    rw [← A.skew]
    simp only [C,transpose_add,transpose_one,transpose_smul]
    module
  have lb : (63/64:ℝ) • (1 : Mat (Fin n)) ≤ (1/2:ℝ) • (C+C.transpose) := by
    rw [hs, ← sub_nonneg]
    have h1 : 0 ≤ A.T + A.T.transpose + 1 := by
      rw [← neg_le_iff_add_nonneg]
      exact A.sym
    have h2 := (h1.posSemidef.smul (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2))).nonneg
    have h3 := ((PosSemidef.one : (1 : Mat (Fin n)).PosSemidef).smul ht2).nonneg
    convert add_nonneg h2 h3 using 1
    module
  have hg := A.gram
  rw [Nat.cast_pow] at hg
  have hD := MO387302.norm_of_gram_bound A.D (k:ℝ) hk0.le hg
  have ub : ‖(1/2:ℝ) • (C-C.transpose)‖ ≤ 1/32 := by
    rw [hv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ht (by norm_num))]
    calc
      (t/2) * ‖A.D.transpose-A.D‖ ≤ (t/2)*(‖A.D.transpose‖+‖A.D‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (t/2)*((k:ℝ)+k) := by
        rw [MO387302.norm_transp]
        exact mul_le_mul_of_nonneg_left (add_le_add hD hD) (by positivity)
      _ = 1/32 := by dsimp [t]; field_simp; norm_num
  obtain ⟨hpd,hS⟩ := MO387302.whiten_small_skew lb ub
  refine ⟨C,?_,?_,hpd,hS,?_⟩
  · intro i j hij
    have hlt : i < j := hij
    simp [C,one_apply,hlt.ne,A.strict i j hlt.le]
  · intro i
    simp [C,A.strict i i le_rfl]
  · let j : Fin n := 0
    let x := fun i ↦ A.P i j
    have hx : x ≠ 0 := fun he ↦ (A.positive_entry j j).ne' (congrFun he j)
    have he : (A.T+A.T.transpose) *ᵥ x = ((k:ℝ)^2) • x := by
      funext i
      have h : ((A.T+A.T.transpose)*A.P) i j = ((k^2:ℕ):ℝ) * A.P i j :=
        congrFun (congrFun A.eigen i) j
      change ((A.T + A.T.transpose)*A.P) i j = (k:ℝ)^2 * A.P i j
      simpa only [Nat.cast_pow] using h
    have hq := congrArg (fun v ↦ x ⬝ᵥ v) he
    simp only [add_mulVec,dotProduct_add,dotProduct_transpose_mulVec,dotProduct_smul,
      smul_eq_mul] at hq
    refine ⟨x,hx,?_⟩
    simp only [C,add_mulVec,one_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
    apply le_of_eq
    dsimp [t]
    field_simp
    linarith

end MO387302.Dyadic

namespace MO387302

open Matrix WithLp
open scoped Matrix.Norms.L2Operator Kronecker BigOperators

theorem exists_growth_index (C : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧
      C * Real.log (2 * (2:ℝ) ^ (3*k^2)) <
        (87/200:ℝ) * (1 + (k:ℝ)/64)^3 - 6/25 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (100000000 * (|C| + 1))
  have hc := abs_nonneg C
  have hk1 : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    norm_num at hk
    linarith
  refine ⟨k, hk1, ?_⟩
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have h2 : (1:ℝ) ≤ (k:ℝ)^2 := by nlinarith [sq_nonneg ((k:ℝ)-1)]
  have hp := mul_lt_mul_of_pos_right hk (show 0 < (k:ℝ)^2 by positivity)
  have ht : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have ht' : Real.log 2 ≤ 1 := by
    convert Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num) using 1
    norm_num
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  have hb : C * ((1 + 3*(k:ℝ)^2) * Real.log 2) ≤ |C| * (1 + 3*(k:ℝ)^2) := calc
    _ ≤ |C| * ((1 + 3*(k:ℝ)^2) * Real.log 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) ht') hc
  nlinarith [mul_nonneg hc (sub_nonneg.mpr h2)]

private theorem euclidean_sq (I : Type*) [Fintype I] (f : I → ℝ) :
    ‖(toLp 2 f : EuclideanSpace ℝ I)‖ ^ 2 = ∑ i, (f i) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]

theorem mulVec_sq_bound {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (f : I → ℝ) :
    ∑ i, ((A *ᵥ f) i)^2 ≤ ‖A‖^2 * ∑ i, (f i)^2 := by
  have h := (toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (toLp 2 f)
  rw [toEuclideanCLM_toLp] at h
  have h2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 h
  simpa only [mul_pow, euclidean_sq, Matrix.cstar_norm_def] using h2

private theorem norm_le_of_sq_bound {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ f : I → ℝ, ∑ i, ((A *ᵥ f) i)^2 ≤ r^2 * ∑ i, (f i)^2) : ‖A‖ ≤ r := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  change ‖(toLp 2 (A *ᵥ ofLp x) : EuclideanSpace ℝ I)‖ ≤ r * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).1
  rw [mul_pow, euclidean_sq, ← toLp_ofLp 2 x, euclidean_sq]
  exact h _

theorem norm_kronecker_one_le {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I I ℝ) :
    ‖A ⊗ₖ (1 : Matrix J J ℝ)‖ ≤ ‖A‖ := by
  apply norm_le_of_sq_bound _ _ (norm_nonneg _)
  intro x
  have hs (i : I) (j : J) :
      ((A ⊗ₖ (1 : Matrix J J ℝ)) *ᵥ x) (i,j) = (A *ᵥ fun k ↦ x (k,j)) i := by
    simp [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, one_apply,
      mul_ite, ite_mul]
  simp only [Fintype.sum_prod_type, hs]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun (i:I) (j:J) ↦ (x (i,j))^2),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mulVec_sq_bound A _

theorem norm_one_kronecker_le {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (B : Matrix J J ℝ) :
    ‖(1 : Matrix I I ℝ) ⊗ₖ B‖ ≤ ‖B‖ := by
  apply norm_le_of_sq_bound _ _ (norm_nonneg _)
  intro x
  have hs (i : I) (j : J) :
      (((1 : Matrix I I ℝ) ⊗ₖ B) *ᵥ x) (i,j) = (B *ᵥ fun k ↦ x (i,k)) j := by
    simp [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, one_apply,
      ite_mul, Finset.sum_ite_irrel]
  simp only [Fintype.sum_prod_type, hs, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [Finset.mul_sum] using mulVec_sq_bound B (fun j ↦ x (i,j))

theorem norm_kronecker_le {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I I ℝ) (B : Matrix J J ℝ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have he : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix J J ℝ)) * ((1 : Matrix I I ℝ) ⊗ₖ B) := by
    simpa using mul_kronecker_mul A (1 : Matrix I I ℝ) (1 : Matrix J J ℝ) B
  rw [he]
  exact (norm_mul_le _ _).trans <| mul_le_mul (norm_kronecker_one_le A)
    (norm_one_kronecker_le B) (norm_nonneg _) (norm_nonneg _)


theorem norm_kronecker_sub_one_le {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    (A : Matrix I I ℝ) (B : Matrix J J ℝ) {a b : ℝ} (hA : ‖A-1‖ ≤ a) (hB : ‖B-1‖ ≤ b) :
    ‖A ⊗ₖ B - 1‖ ≤ (1+a)*(1+b)-1 := by
  have he : A ⊗ₖ B - 1 = (A-1) ⊗ₖ B + (1 : Matrix I I ℝ) ⊗ₖ (B-1) := by
    ext i j
    simp [kroneckerMap_apply, one_apply, Prod.ext_iff]
    split_ifs <;> simp_all <;> ring
  have hbn : ‖B‖ ≤ 1+b := calc
    ‖B‖ = ‖1+(B-1)‖ := by rw [add_sub_cancel]
    _ ≤ ‖(1 : Matrix J J ℝ)‖+‖B-1‖ := norm_add_le _ _
    _ ≤ _ := by simpa using hB
  rw [he]
  calc
    _ ≤ ‖(A-1) ⊗ₖ B‖ + ‖(1:Matrix I I ℝ) ⊗ₖ (B-1)‖ := norm_add_le _ _
    _ ≤ ‖A-1‖*‖B‖+‖B-1‖ :=
      add_le_add (norm_kronecker_le _ _) (norm_one_kronecker_le _)
    _ ≤ a*(1+b)+b := add_le_add
      (mul_le_mul hA hbn (norm_nonneg _) ((norm_nonneg _).trans hA)) hB
    _ = _ := by ring

theorem tensor_cube_close_to_one {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Matrix I I ℝ) (h : ‖A-1‖ ≤ 1/31) :
    ‖(A ⊗ₖ A) ⊗ₖ A - 1‖ ≤ 2977/29791 := by
  have hi := norm_kronecker_sub_one_le (A ⊗ₖ A) A (norm_kronecker_sub_one_le A A h h) h
  norm_num at hi ⊢
  exact hi

theorem transpose_kronecker_real {I J : Type*}
    (A : Matrix I I ℝ) (B : Matrix J J ℝ) :
    (A ⊗ₖ B).transpose = A.transpose ⊗ₖ B.transpose := rfl

theorem kronecker_congruence {I J : Type*} [Fintype I] [Fintype J]
    (A S : Matrix I I ℝ) (B T : Matrix J J ℝ) :
    (S ⊗ₖ T)*(A ⊗ₖ B)*(S ⊗ₖ T).transpose =
      (S*A*S.transpose) ⊗ₖ (T*B*T.transpose) := by
  rw [transpose_kronecker_real, ← mul_kronecker_mul, ← mul_kronecker_mul]

theorem normalized_tensor_cube {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (C S : Matrix I I ℝ) (h : ‖S*C*S.transpose-1‖ ≤ 1/31) :
    let R := (S ⊗ₖ S) ⊗ₖ S
    let B := (C ⊗ₖ C) ⊗ₖ C
    ‖R * B * R.transpose - 1‖ ≤ 2977/29791 := by
  dsimp only
  rw [kronecker_congruence, kronecker_congruence]
  exact tensor_cube_close_to_one _ h

/-- A product matrix acting on a decomposable vector acts separately on each factor. -/
theorem tensor_mulVec {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℝ) (B : Matrix J J ℝ) (x : I → ℝ) (y : J → ℝ)
    (i : I) (j : J) :
    ((A ⊗ₖ B) *ᵥ (fun ij ↦ x ij.1 * y ij.2)) (i,j) = (A *ᵥ x) i * (B *ᵥ y) j := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- The quadratic value of a Kronecker product on a decomposable vector factors. -/
theorem tensor_dot_mulVec {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℝ) (B : Matrix J J ℝ) (x : I → ℝ) (y : J → ℝ) :
    let z : I × J → ℝ := fun ij ↦ x ij.1 * y ij.2
    z ⬝ᵥ (A ⊗ₖ B) *ᵥ z = (x ⬝ᵥ A *ᵥ x) * (y ⬝ᵥ B *ᵥ y) := by
  dsimp only
  simp only [dotProduct, Fintype.sum_prod_type, tensor_mulVec]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Symmetric and alternating parts, with the Euclidean transpose convention. -/
noncomputable def symM {I : Type*} (B : Matrix I I ℝ) := (1/2:ℝ) • (B+B.transpose)
noncomputable def skewM {I : Type*} (B : Matrix I I ℝ) := (1/2:ℝ) • (B-B.transpose)

theorem symM_congr {I : Type*} [Fintype I] (R B : Matrix I I ℝ) :
    symM (R*B*R.transpose) = R * symM B * R.transpose := by
  simp only [symM, transpose_mul, transpose_transpose, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

theorem skewM_congr {I : Type*} [Fintype I] (R B : Matrix I I ℝ) :
    skewM (R*B*R.transpose) = R * skewM B * R.transpose := by
  simp only [skewM, transpose_mul, transpose_transpose, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

theorem norm_symM_skewM_le {I : Type*} [Fintype I] [DecidableEq I] (B : Matrix I I ℝ) :
    ‖symM B‖ ≤ ‖B‖ ∧ ‖skewM B‖ ≤ ‖B‖ := by
  have hT : ‖B.transpose‖ = ‖B‖ := l2_opNorm_conjTranspose B
  have hp := norm_add_le B B.transpose
  have hm := norm_sub_le B B.transpose
  rw [hT] at hp hm
  simp only [symM, skewM, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  constructor <;> linarith

theorem parts_sub_one {I : Type*} [DecidableEq I] (B : Matrix I I ℝ) :
    symM (B-1) = symM B - 1 ∧ skewM (B-1) = skewM B := by
  constructor <;> simp only [symM, skewM, transpose_sub, transpose_one] <;> module

theorem quadratic_le_norm {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (x : I → ℝ) : |x ⬝ᵥ A *ᵥ x| ≤ ‖A‖ * (x ⬝ᵥ x) := by
  let v : EuclideanSpace ℝ I := toLp 2 x
  let f := toEuclideanCLM (𝕜 := ℝ) A
  have hi := abs_real_inner_le_norm v (f v)
  have hh := f.le_opNorm v
  have hd : ‖v‖^2 = x ⬝ᵥ x := by
    simpa only [v, dotProduct, pow_two] using euclidean_sq I x
  change |x ⬝ᵥ A *ᵥ x| ≤ ‖f‖ * (x ⬝ᵥ x)
  calc
    _ ≤ ‖v‖ * ‖f v‖ := by simpa only [f, inner_toEuclideanCLM] using hi
    _ ≤ ‖v‖ * (‖f‖*‖v‖) := mul_le_mul_of_nonneg_left hh (norm_nonneg _)
    _ = _ := by rw [← hd]; ring

theorem quadratic_symM {I : Type*} [Fintype I] (B : Matrix I I ℝ) (x : I → ℝ) :
    x ⬝ᵥ (symM B) *ᵥ x = x ⬝ᵥ B *ᵥ x := by
  simp only [symM, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul,
    mulVec_transpose]
  have h : x ⬝ᵥ (x ᵥ* B) = x ⬝ᵥ B *ᵥ x := by rw [dotProduct_mulVec, dotProduct_comm]
  rw [h]
  ring

theorem symM_posDef_of_close {I : Type*} [Fintype I] [DecidableEq I] (B : Matrix I I ℝ)
    (h : ‖B-1‖ < 1) : (symM B).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · change (symM B).conjTranspose = symM B
    simp [symM, conjTranspose_eq_transpose_of_trivial, add_comm]
  · intro x hx
    simp only [star_trivial, quadratic_symM]
    have hb := quadratic_le_norm (B-1) x
    rw [sub_mulVec, one_mulVec, dotProduct_sub] at hb
    have hp : 0 < x ⬝ᵥ x := by simpa using (dotProduct_self_star_pos_iff (v := x)).2 hx
    have hlt := mul_lt_mul_of_pos_right h hp
    have hlow := neg_le_of_abs_le hb
    linarith

theorem whitening_skew_bound {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (B Z : Matrix I I ℝ) (h : ‖B-1‖ ≤ 1/8) (hw : Z * symM B * Z.transpose = 1) :
    ‖Z * skewM B * Z.transpose‖ < 1/2 := by
  have hs := norm_symM_skewM_le (B-1)
  rw [(parts_sub_one B).1,(parts_sub_one B).2] at hs
  have ht : ‖Z.transpose‖ = ‖Z‖ := l2_opNorm_conjTranspose Z
  have hnorm (Q : Matrix I I ℝ) : ‖Z*Q*Z.transpose‖ ≤ ‖Z‖^2 * ‖Q‖ := by
    calc
      _ ≤ (‖Z‖*‖Q‖)*‖Z.transpose‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = _ := by rw [ht]; ring
  have hz : ‖Z*Z.transpose‖ = ‖Z‖^2 := by
    have hh := l2_opNorm_conjTranspose_mul_self Z.transpose
    simpa [conjTranspose_eq_transpose_of_trivial, ht, pow_two] using hh
  have he : Z*Z.transpose = (1 : Matrix I I ℝ) - Z*(symM B-1)*Z.transpose := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hw, Matrix.mul_one]
    abel
  have hzn : ‖Z‖^2 ≤ 1 + ‖Z‖^2 * (1/8:ℝ) := calc
    _ = ‖Z*Z.transpose‖ := hz.symm
    _ ≤ ‖(1 : Matrix I I ℝ)‖+‖Z*(symM B-1)*Z.transpose‖ := by
      rw [he]; exact norm_sub_le _ _
    _ ≤ _ := by simpa using add_le_add_left ((hnorm _).trans
      (mul_le_mul_of_nonneg_left (hs.1.trans h) (sq_nonneg _))) 1
  have hsk := (hnorm (skewM B)).trans
    (mul_le_mul_of_nonneg_left (hs.2.trans h) (sq_nonneg _))
  linarith


theorem norm_submatrix_equiv_le {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (e : J ≃ I) (A : Matrix I I ℝ) : ‖A.submatrix e e‖ ≤ ‖A‖ := by
  apply norm_le_of_sq_bound _ _ (norm_nonneg _)
  intro f
  have h := mulVec_sq_bound A (f ∘ e.symm)
  rw [submatrix_mulVec_equiv]
  simp only [Function.comp_apply] at h ⊢
  rw [e.sum_comp (fun i ↦ ((A *ᵥ (f ∘ e.symm)) i)^2)]
  rw [e.symm.sum_comp (fun j ↦ (f j)^2)] at h
  exact h

theorem norm_submatrix_equiv_eq {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (e : J ≃ I) (A : Matrix I I ℝ) : ‖A.submatrix e e‖ = ‖A‖ := by
  apply le_antisymm (norm_submatrix_equiv_le e A)
  simpa using norm_submatrix_equiv_le e.symm (A.submatrix e e)

theorem symM_posDef_of_congruence_close {I : Type*} [Fintype I] [DecidableEq I]
    (B R : Matrix I I ℝ) (hR : IsUnit R) (h : ‖R*B*R.transpose-1‖ < 1) :
    (symM B).PosDef := by
  have he := symM_posDef_of_close _ h
  rw [symM_congr] at he
  have hi := (isUnit_nonsing_inv_iff.mpr hR)
  have hp := he.mul_mul_conjTranspose_same
    (vecMul_injective_of_isUnit hi)
  have hU := (isUnit_iff_isUnit_det _).mp hR
  have hr : R.transpose * R⁻¹.transpose = 1 := by
    rw [← Matrix.transpose_mul, R.nonsing_inv_mul hU, Matrix.transpose_one]
  rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    R.nonsing_inv_mul hU, Matrix.one_mul, Matrix.mul_assoc, hr, Matrix.mul_one] at hp
  exact hp

theorem skew_bound_of_congruence_close {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (B R T : Matrix I I ℝ) (hR : IsUnit R) (h : ‖R*B*R.transpose-1‖ ≤ 1/8)
    (hT : T*symM B*T.transpose = 1) : ‖T*skewM B*T.transpose‖ < 1/2 := by
  have hi : T*R⁻¹*R = T := nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp hR)
  have he (A : Matrix I I ℝ) :
      T*R⁻¹*(R*A*R.transpose)*(T*R⁻¹).transpose = T*A*T.transpose := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, Matrix.mul_assoc (T*A),
      ← Matrix.transpose_mul, hi]
  have hw : T*R⁻¹*symM (R*B*R.transpose)*(T*R⁻¹).transpose = 1 := by
    rw [symM_congr, he, hT]
  have hh := whitening_skew_bound (R*B*R.transpose) (T*R⁻¹) h hw
  rwa [skewM_congr, he] at hh

theorem cubic_rayleigh_bound {I : Type*} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℝ) (x : I → ℝ) (hx : x ≠ 0) (v : ℝ) (hv : 0 ≤ v)
    (hq : v*(x ⬝ᵥ x) ≤ x ⬝ᵥ C *ᵥ x) :
    v^3 ≤ ‖symM ((C ⊗ₖ C) ⊗ₖ C)‖ := by
  let y : I×I → ℝ := fun ij ↦ x ij.1*x ij.2
  let z : (I×I)×I → ℝ := fun ij ↦ y ij.1*x ij.2
  have hq3 (A : Matrix I I ℝ) : z ⬝ᵥ ((A ⊗ₖ A) ⊗ₖ A) *ᵥ z = (x ⬝ᵥ A *ᵥ x)^3 := by
    rw [show z ⬝ᵥ ((A ⊗ₖ A) ⊗ₖ A) *ᵥ z = (y ⬝ᵥ (A ⊗ₖ A) *ᵥ y)*(x ⬝ᵥ A *ᵥ x) from
      tensor_dot_mulVec _ _ _ _, show y ⬝ᵥ (A ⊗ₖ A) *ᵥ y = (x ⬝ᵥ A *ᵥ x)*(x ⬝ᵥ A *ᵥ x)
        from tensor_dot_mulVec _ _ _ _]
    ring
  have hself : z ⬝ᵥ z = (x ⬝ᵥ x)^3 := by simpa using hq3 1
  have hp : 0 < x ⬝ᵥ x := by simpa using (dotProduct_self_star_pos_iff (v := x)).2 hx
  have hnorm := quadratic_le_norm (symM ((C ⊗ₖ C) ⊗ₖ C)) z
  rw [quadratic_symM, hq3, hself] at hnorm
  have hpos := mul_nonneg hv hp.le
  have hcube := pow_le_pow_left₀ hpos hq 3
  rw [mul_pow] at hcube
  exact le_of_mul_le_mul_right (hcube.trans ((le_abs_self _).trans hnorm)) (pow_pos hp 3)


theorem matrix_eq_symM_add_skewM {I : Type*} (C : Matrix I I ℝ) : C = symM C + skewM C := by
  ext i j
  simp [symM, skewM]
  ring

theorem seed_normalized_close {I : Type*} [Fintype I] [DecidableEq I] (C S : Matrix I I ℝ)
    (hS : S*symM C*S.transpose = 1) (hK : ‖S*skewM C*S.transpose‖ ≤ 1/31) :
    ‖S*C*S.transpose-1‖ ≤ 1/31 := by
  conv_lhs => congr; lhs; lhs; rhs; rw [matrix_eq_symM_add_skewM C]
  rw [Matrix.mul_add, Matrix.add_mul, hS, add_sub_cancel_left]
  exact hK

/-- A cube tensor is a large positive quadratic form with a uniformly small normalized
alternating part. This theorem applies in the original arbitrary index type. -/
theorem tensor_cube_certificate {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (C S : Matrix I I ℝ) (hS : IsUnit S) (hH : S*symM C*S.transpose = 1)
    (hK : ‖S*skewM C*S.transpose‖ ≤ 1/31)
    (x : I → ℝ) (hx : x ≠ 0) (v : ℝ) (hv : 0 ≤ v) (hq : v*(x ⬝ᵥ x) ≤ x ⬝ᵥ C *ᵥ x) :
    let B := (C ⊗ₖ C) ⊗ₖ C
    (symM B).PosDef ∧
    (∀ T : Matrix ((I×I)×I) ((I×I)×I) ℝ, T*symM B*T.transpose = 1 →
      ‖T*skewM B*T.transpose‖ < 1/2) ∧
    v^3 ≤ ‖symM B‖ := by
  let R := (S ⊗ₖ S) ⊗ₖ S
  let B := (C ⊗ₖ C) ⊗ₖ C
  have hR : IsUnit R := (Matrix.IsUnit.kronecker hS hS).kronecker hS
  have hclose : ‖R*B*R.transpose-1‖ ≤ 2977/29791 :=
    normalized_tensor_cube C S (seed_normalized_close C S hH hK)
  exact ⟨symM_posDef_of_congruence_close B R hR (lt_of_le_of_lt hclose (by norm_num)),
    fun T hT ↦ skew_bound_of_congruence_close B R T hR (hclose.trans (by norm_num)) hT,
    cubic_rayleigh_bound C x hx v hv hq⟩

end MO387302

namespace MO387302
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

abbrev Triple (n : ℕ) := (Fin n × Fin n) × Fin n

def cubeIndex (n : ℕ) : Triple n ≃ Fin (n * n * n) :=
  ((finProdFinEquiv : Fin n × Fin n ≃ Fin (n*n)).prodCongr (Equiv.refl (Fin n))).trans
    finProdFinEquiv

def cubeReindex (n : ℕ) := Matrix.reindexAlgEquiv ℝ ℝ (cubeIndex n)

def cubeMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :=
  cubeReindex n ((C ⊗ₖ C) ⊗ₖ C)

@[simp] theorem cubeReindex_entry {n : ℕ} (A : Matrix (Triple n) (Triple n) ℝ) (i j : Triple n) :
    cubeReindex n A (cubeIndex n i) (cubeIndex n j) = A i j := by
  change A ((cubeIndex n).symm ((cubeIndex n) i)) ((cubeIndex n).symm ((cubeIndex n) j)) = _
  simp

theorem cubeReindex_transpose {n : ℕ} (A : Matrix (Triple n) (Triple n) ℝ) :
    cubeReindex n A.transpose = (cubeReindex n A).transpose := rfl

theorem cubeReindex_norm {n : ℕ} (A : Matrix (Triple n) (Triple n) ℝ) :
    ‖cubeReindex n A‖ = ‖A‖ := norm_submatrix_equiv_eq (cubeIndex n).symm A

theorem cubeReindex_sym {n : ℕ} (A : Matrix (Triple n) (Triple n) ℝ) :
    cubeReindex n (symM A) = symM (cubeReindex n A) := by
  simp only [symM, map_smul, map_add, cubeReindex_transpose]

theorem cubeReindex_skew {n : ℕ} (A : Matrix (Triple n) (Triple n) ℝ) :
    cubeReindex n (skewM A) = skewM (cubeReindex n A) := by
  simp only [skewM, map_smul, map_sub, cubeReindex_transpose]

private theorem cubeIndex_mono {n : ℕ} {a b : Triple n}
    (h1 : a.1.1 ≤ b.1.1) (h2 : a.1.2 ≤ b.1.2) (h3 : a.2 ≤ b.2) :
    cubeIndex n a ≤ cubeIndex n b := by
  change a.2.val + n * (a.1.2.val + n*a.1.1.val) ≤ b.2.val + n * (b.1.2.val + n*b.1.1.val)
  exact Nat.add_le_add h3 (Nat.mul_le_mul_left _ (Nat.add_le_add h2 (Nat.mul_le_mul_left _ h1)))

theorem cubeMatrix_lower {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hc : C.IsLowerTriangular) :
    (cubeMatrix C).IsLowerTriangular := by
  intro i j
  obtain ⟨i,rfl⟩ := (cubeIndex n).surjective i
  obtain ⟨j,rfl⟩ := (cubeIndex n).surjective j
  intro hij
  change cubeIndex n i < cubeIndex n j at hij
  simp only [cubeMatrix, cubeReindex_entry, kroneckerMap_apply]
  by_cases h1 : j.1.1 ≤ i.1.1
  · by_cases h2 : j.1.2 ≤ i.1.2
    · by_cases h3 : j.2 ≤ i.2
      · exact (hij.not_ge (cubeIndex_mono h1 h2 h3)).elim
      · rw [hc (lt_of_not_ge h3), mul_zero]
    · rw [hc (lt_of_not_ge h2), mul_zero, zero_mul]
  · rw [hc (lt_of_not_ge h1), zero_mul, zero_mul]

theorem cubeMatrix_diag {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hc : ∀ i, C i i = 1) :
    ∀ i, cubeMatrix C i i = 1 := by
  intro i
  obtain ⟨i,rfl⟩ := (cubeIndex n).surjective i
  simp [cubeMatrix, kroneckerMap_apply, hc]

theorem cubeReindex_close {n : ℕ} (B R : Matrix (Triple n) (Triple n) ℝ) :
    ‖cubeReindex n R * cubeReindex n B * (cubeReindex n R).transpose - 1‖ =
      ‖R*B*R.transpose-1‖ := by
  rw [← cubeReindex_norm (R*B*R.transpose-1)]
  simp only [map_sub, map_mul, map_one, cubeReindex_transpose]

theorem cubeMatrix_quotient {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    ‖symM (cubeMatrix C)‖ = ‖symM ((C ⊗ₖ C) ⊗ₖ C)‖ := by
  rw [cubeMatrix, ← cubeReindex_sym, cubeReindex_norm]


/-- All data needed for lower whitening and the two-channel gauge, in the ordinary order on Fin. -/
theorem cube_fin_certificate {n : ℕ} [NeZero n]
    (C S : Matrix (Fin n) (Fin n) ℝ) (hl : C.IsLowerTriangular) (hd : ∀ i, C i i = 1)
    (hS : IsUnit S) (hH : S * symM C * S.transpose = 1)
    (hK : ‖S * skewM C * S.transpose‖ ≤ 1/31)
    (x : Fin n → ℝ) (hx : x ≠ 0) (v : ℝ) (hv : 0 ≤ v)
    (hq : v * (x ⬝ᵥ x) ≤ x ⬝ᵥ C *ᵥ x) :
    let B := cubeMatrix C
    B.IsLowerTriangular ∧ (∀ i, B i i = 1) ∧ (symM B).PosDef ∧
      (∀ T, T * symM B * T.transpose = 1 → ‖T * skewM B * T.transpose‖ < 1/2) ∧
      v^3 ≤ ‖symM B‖ := by
  obtain ⟨hp, hw, hq3⟩ := tensor_cube_certificate C S hS hH hK x hx v hv hq
  refine ⟨cubeMatrix_lower hl, cubeMatrix_diag hd, ?_, ?_, (cubeMatrix_quotient C).symm ▸ hq3⟩
  · rw [cubeMatrix, ← cubeReindex_sym]
    exact hp.submatrix (cubeIndex n).symm.injective
  · intro T hT
    obtain ⟨T,rfl⟩ := (cubeReindex n).surjective T
    have hT' : T * symM ((C ⊗ₖ C) ⊗ₖ C) * T.transpose = 1 := by
      apply (cubeReindex n).injective
      simpa only [map_mul, map_one, cubeReindex_sym, cubeReindex_transpose, cubeMatrix] using hT
    have he := hw T hT'
    rw [← cubeReindex_norm (T * skewM ((C ⊗ₖ C) ⊗ₖ C) * T.transpose)] at he
    simpa only [map_mul, cubeReindex_skew, cubeReindex_transpose, cubeMatrix] using he


/-- A unit lower triangular amplifier, with dimension and quantitative estimates. -/
theorem exists_finite_amplifier (k : ℕ) (hk : 1 ≤ k) :
    let n := 2^(k^2)
    ∃ B : Matrix (Fin (n*n*n)) (Fin (n*n*n)) ℝ,
      B.IsLowerTriangular ∧ (∀ i, B i i = 1) ∧ (symM B).PosDef ∧
      (∀ T, T*symM B*T.transpose = 1 → ‖T*skewM B*T.transpose‖ < 1/2) ∧
      (1 + (k:ℝ)/64)^3 ≤ ‖symM B‖ := by
  let n := 2^(k^2)
  have : NeZero n := ⟨by dsimp [n]; positivity⟩
  obtain ⟨C,hl,hd,_,⟨S,hS,hH,hK⟩,x,hx,hq⟩ := Dyadic.exists_seed k hk
  exact ⟨cubeMatrix C, @cube_fin_certificate n inferInstance C S hl hd hS hH hK x hx
    (1+(k:ℝ)/64) (by positivity) hq⟩

end MO387302

namespace MO387302.Gauge
open Matrix

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Channels (n : ℕ) := Matrix (Fin 2) (Fin 2) (M n)

def indexEquiv (n : ℕ) : Fin 2 × Fin n ≃ Fin (n * 2) :=
  (Equiv.prodComm (Fin 2) (Fin n)).trans finProdFinEquiv

def flatten {n : ℕ} : Channels n ≃ₐ[ℝ] M (n*2) :=
  (Matrix.compAlgEquiv _ _ _ _).trans (Matrix.reindexAlgEquiv ℝ ℝ (indexEquiv n))

@[simp] theorem flatten_entry {n : ℕ} (Z : Channels n) (s t : Fin 2) (i j : Fin n) :
    flatten Z (indexEquiv n (s,i)) (indexEquiv n (t,j)) = Z s t i j := by
  change Z ((indexEquiv n).symm (indexEquiv n (s,i))).1
    ((indexEquiv n).symm (indexEquiv n (t,j))).1
    ((indexEquiv n).symm (indexEquiv n (s,i))).2
    ((indexEquiv n).symm (indexEquiv n (t,j))).2 = _
  simp

def rot (n : ℕ) : Channels n := !![3,1;-1,3]
def rotT (n : ℕ) : Channels n := !![3,-1;1,3]
def mixL {n : ℕ} (Z : Channels n) : Channels n := (1/10 : ℝ) • (rot n * Z * rotT n)
def mixU {n : ℕ} (Z : Channels n) : Channels n := (1/10 : ℝ) • (rotT n * Z * rot n)
def coupled {n : ℕ} (A : M n) : Channels n :=
  !![(5/4 : ℝ) • A, (3/4 : ℝ) • (1 : M n); (-3/4 : ℝ) • (1 : M n), (-5/4 : ℝ) • A]

end MO387302.Gauge

namespace MO387302.Gauge
open Matrix
open scoped Matrix


variable {n : ℕ}

def strictPart (B : M n) : M n := fun i j => if j < i then B i j else 0

theorem strictPart_lower (B : M n) : (strictPart B).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  simp [strictPart, not_lt_of_ge hij.le]

theorem residual_upper (B : M n) : (B - strictPart B).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  simp [strictPart, hij]

private theorem diag_lower_mul {P Q : M n}
    (hP : P.IsLowerTriangular) (hQ : Q.IsLowerTriangular) (i : Fin n) :
    (P * Q) i i = P i i * Q i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hj|hj
    · rw [hQ (show j < i from hj), mul_zero]
    · rw [hP (show i < j from hj), zero_mul]
  · simp

private theorem diag_upper_mul {P Q : M n}
    (hP : P.IsUpperTriangular) (hQ : Q.IsUpperTriangular) (i : Fin n) :
    (P * Q) i i = P i i * Q i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hj|hj
    · rw [hP (show j < i from hj), zero_mul]
    · rw [hQ (show i < j from hj), mul_zero]
  · simp

private theorem tri_smul {α : Type*} [LT α] {f : Fin n → α} {X : M n}
    (h : X.BlockTriangular f) (a : ℝ) : (a • X).BlockTriangular f := by
  intro i j hij
  simp [h hij]

/-- A triangular split with an arbitrarily prescribed lower diagonal. -/
theorem solve_channel (P Q : M n) (hp : IsUnit P) (hq : IsUnit Q)
    (hpl : P.IsLowerTriangular) (hqu : Q.IsUpperTriangular) (a b : ℝ) :
    ∃ L U : M n, L.IsLowerTriangular ∧ U.IsUpperTriangular ∧
      (∀ i, L i i = b) ∧ (∀ i, U i i = a * (P⁻¹ * Q⁻¹) i i - b) ∧
      L * (P * Q) + (P * Q) * U = a • (1 : M n) := by
  classical
  let _ : Invertible P := hp.invertible
  let _ : Invertible Q := hq.invertible
  have hpi := blockTriangular_inv_of_blockTriangular hpl
  have hqi := blockTriangular_inv_of_blockTriangular hqu
  let B := a • (P⁻¹ * Q⁻¹)
  let D := strictPart B + b • (1 : M n)
  let E := (B - strictPart B) - b • (1 : M n)
  have hD : D.IsLowerTriangular :=
    (strictPart_lower B).add (tri_smul (blockTriangular_one (b := OrderDual.toDual)) b)
  have hE : E.IsUpperTriangular :=
    (residual_upper B).sub (tri_smul (blockTriangular_one (b := id)) b)
  refine ⟨P * D * P⁻¹, Q⁻¹ * E * Q, (hpl.mul hD).mul hpi, (hqi.mul hE).mul hqu, ?_, ?_, ?_⟩
  · intro i
    have h : P i i * P⁻¹ i i = 1 := by
      rw [← diag_lower_mul hpl hpi, Matrix.mul_inv_of_invertible]
      simp
    rw [diag_lower_mul (hpl.mul hD) hpi, diag_lower_mul hpl hD]
    simp [D, strictPart]
    linear_combination b * h
  · intro i
    have h : Q⁻¹ i i * Q i i = 1 := by
      rw [← diag_upper_mul hqi hqu, Matrix.inv_mul_of_invertible]
      simp
    rw [diag_upper_mul (hqi.mul hE) hqu, diag_upper_mul hqi hE]
    simp [E, B, strictPart]
    linear_combination (a * (P⁻¹ * Q⁻¹) i i - b) * h
  · calc
      P * D * P⁻¹ * (P * Q) + P * Q * (Q⁻¹ * E * Q) = P * (D + E) * Q := by
        simp only [Matrix.mul_assoc, Matrix.inv_mul_cancel_left_of_invertible,
          Matrix.mul_inv_cancel_left_of_invertible, Matrix.add_mul, Matrix.mul_add]
      _ = a • (1 : M n) := by
        have hDE : D + E = B := by dsimp [D, E]; abel
        rw [hDE]
        simp only [B, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
          Matrix.mul_inv_of_invertible, Matrix.one_mul, Matrix.inv_mul_of_invertible]

/-- The homogeneous solution that transfers one lower factor to the other. -/
theorem cross_channel (P Q S T : M n) (hq : IsUnit Q) (hs : IsUnit S)
    (hadd : P * Q + S * T = (2 : ℝ) • (1 : M n)) (a b : ℝ) :
    (a • (1 : M n) + b • (P * S⁻¹)) * (S * T) +
      (P * Q) * (a • (1 : M n) - b • (Q⁻¹ * T)) =
        (2 * a) • (1 : M n) := by
  let _ : Invertible Q := hq.invertible
  let _ : Invertible S := hs.invertible
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.inv_mul_cancel_left_of_invertible,
    Matrix.mul_inv_cancel_left_of_invertible]
  calc
    a • (S * T) + b • (P * T) + (a • (P * Q) - b • (P * T)) =
        a • (P * Q + S * T) := by rw [smul_add]; abel
    _ = (2 * a) • (1 : M n) := by rw [hadd, smul_smul, mul_comm a]


private theorem pivot_middle (P Q : M n) (d : Fin n → ℝ) (i : Fin n) :
    (P⁻¹ * (diagonal d * Qᵀ)⁻¹) i i = (Q⁻¹ * (diagonal d * Pᵀ)⁻¹) i i := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
    ← Matrix.transpose_nonsing_inv, Matrix.inv_diagonal, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_diagonal, Matrix.mul_diagonal]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem inv_diag_lower {P : M n} (hp : IsUnit P) (hl : P.IsLowerTriangular)
    (hd : ∀ i, P i i = 1) (i : Fin n) : P⁻¹ i i = 1 := by
  let _ : Invertible P := hp.invertible
  have := diag_lower_mul hl (blockTriangular_inv_of_blockTriangular hl) i
  simpa [hd] using this.symm

private theorem inv_diag_upper {P : M n} (hp : IsUnit P) (hu : P.IsUpperTriangular)
    (i : Fin n) : P⁻¹ i i * P i i = 1 := by
  let _ : Invertible P := hp.invertible
  rw [← diag_upper_mul (blockTriangular_inv_of_blockTriangular hu) hu, Matrix.inv_mul_of_invertible]
  simp

/-- Channel equations and the two analytic data retained after solving them. -/
structure ChannelData (A P Q : M n) where
  L : Channels n
  U : Channels n
  lower : ∀ s t, (L s t).IsLowerTriangular
  upper : ∀ s t, (U s t).IsUpperTriangular
  lowerDiag : ∀ i, !![L 0 0 i i, L 0 1 i i; L 1 0 i i, L 1 1 i i] =
      (!![-9/40, -3/40; 27/40, 9/40] : Matrix (Fin 2) (Fin 2) ℝ)
  upperDiag : ∀ i, 3 * (U 0 0 i i - U 1 1 i i) + 9 * U 1 0 i i - U 0 1 i i = 0
  compression : L 1 0 = (6/25 : ℝ) • (1 : M n) + (87/200 : ℝ) • (Q * P⁻¹)
  equation : L * diagonal ![1+A, 1-A] + diagonal ![1+A, 1-A] * U =
      (!![(16/25 : ℝ) • (1 : M n), (-12/25 : ℝ) • (1 : M n);
        (12/25 : ℝ) • (1 : M n), (16/25 : ℝ) • (1 : M n)] : Channels n)

theorem make_channels (A P Q : M n) (d : Fin n → ℝ)
    (hp : IsUnit P) (hq : IsUnit Q) (hd : IsUnit (diagonal d))
    (hlp : P.IsLowerTriangular) (hlq : Q.IsLowerTriangular)
    (hdp : ∀ i, P i i = 1) (hdq : ∀ i, Q i i = 1)
    (hplus : 1 + A = P * (diagonal d * Qᵀ))
    (hminus : 1 - A = Q * (diagonal d * Pᵀ)) : Nonempty (ChannelData A P Q) := by
  let V := diagonal d * Qᵀ
  let W := diagonal d * Pᵀ
  have hv : IsUnit V := hd.mul ((Matrix.isUnit_transpose _).mpr hq)
  have hw : IsUnit W := hd.mul ((Matrix.isUnit_transpose _).mpr hp)
  have hvu : V.IsUpperTriangular := (blockTriangular_diagonal (b := id) d).mul
    (fun i j h => hlq (show j < i from h))
  have hwu : W.IsUpperTriangular := (blockTriangular_diagonal (b := id) d).mul
    (fun i j h => hlp (show j < i from h))
  let _ : Invertible P := hp.invertible
  let _ : Invertible Q := hq.invertible
  let _ : Invertible V := hv.invertible
  let _ : Invertible W := hw.invertible
  have hvd (i : Fin n) : V i i = W i i := by simp [V, W, diagonal_mul, hdp, hdq]
  obtain ⟨Lp, Up, hl1, hu1, dlp, dup, eqp⟩ := solve_channel P V hp hv hlp hvu (16/25) (-9/40)
  obtain ⟨Lm, Um, hl2, hu2, dlm, dum, eqm⟩ := solve_channel Q W hq hw hlq hwu (16/25) (9/40)
  let L12 := (-6/25 : ℝ) • (1 : M n) + (33/200 : ℝ) • (P * Q⁻¹)
  let L21 := (6/25 : ℝ) • (1 : M n) + (87/200 : ℝ) • (Q * P⁻¹)
  let U12 := (-6/25 : ℝ) • (1 : M n) - (33/200 : ℝ) • (V⁻¹ * W)
  let U21 := (6/25 : ℝ) • (1 : M n) - (87/200 : ℝ) • (W⁻¹ * V)
  have hup : P * V + Q * W = (2 : ℝ) • (1 : M n) := by
    change P * (diagonal d * Qᵀ) + Q * (diagonal d * Pᵀ) = _
    rw [← hplus, ← hminus, two_smul]; abel
  have hlo (c : ℝ) : (c • (1 : M n)).IsLowerTriangular :=
    tri_smul (blockTriangular_one (b := OrderDual.toDual)) c
  have hupper (c : ℝ) : (c • (1 : M n)).IsUpperTriangular :=
    tri_smul (blockTriangular_one (b := id)) c
  have l12 : L12.IsLowerTriangular := (hlo _).add (tri_smul
    (hlp.mul (blockTriangular_inv_of_blockTriangular hlq)) _)
  have l21 : L21.IsLowerTriangular := (hlo _).add (tri_smul
    (hlq.mul (blockTriangular_inv_of_blockTriangular hlp)) _)
  have u12 : U12.IsUpperTriangular := (hupper _).sub (tri_smul
    ((blockTriangular_inv_of_blockTriangular hvu).mul hwu) _)
  have u21 : U21.IsUpperTriangular := (hupper _).sub (tri_smul
    ((blockTriangular_inv_of_blockTriangular hwu).mul hvu) _)
  refine ⟨⟨!![Lp,L12; L21,Lm], !![Up,U12; U21,Um], ?_, ?_, ?_, ?_, rfl, ?_⟩⟩
  · intro i j; fin_cases i <;> fin_cases j <;> first | exact hl1 | exact hl2 | exact l12 | exact l21
  · intro i j; fin_cases i <;> fin_cases j <;> first | exact hu1 | exact hu2 | exact u12 | exact u21
  · intro i
    ext s t
    fin_cases s <;> fin_cases t <;>
      norm_num [L12, L21, dlp, dlm, diag_lower_mul hlq (blockTriangular_inv_of_blockTriangular hlp),
        diag_lower_mul hlp (blockTriangular_inv_of_blockTriangular hlq), hdp, hdq,
        inv_diag_lower hp hlp hdp, inv_diag_lower hq hlq hdq]
  · intro i
    have h12 : (V⁻¹ * W) i i = 1 := by
      rw [diag_upper_mul (blockTriangular_inv_of_blockTriangular hvu) hwu, ← hvd]
      exact inv_diag_upper hv hvu i
    have h21 : (W⁻¹ * V) i i = 1 := by
      rw [diag_upper_mul (blockTriangular_inv_of_blockTriangular hwu) hvu, hvd]
      exact inv_diag_upper hw hwu i
    have heq : (P⁻¹ * V⁻¹) i i = (Q⁻¹ * W⁻¹) i i := pivot_middle P Q d i
    norm_num [U12, U21, dup, dum, h12, h21, heq]
  · have e12 := cross_channel P V Q W hv hq hup (-6/25) (33/200)
    have e21 := cross_channel Q W P V hw hp (add_comm (Q*W) (P*V) ▸ hup) (6/25) (87/200)
    change 1+A = P*V at hplus
    change 1-A = Q*W at hminus
    ext s t : 1
    fin_cases s <;> fin_cases t <;> simp [Matrix.vecMul_diagonal, Matrix.diagonal_mul, hplus, hminus]
    · exact eqp
    · simpa only [show (2:ℝ)*(-6/25) = -12/25 by norm_num] using e12
    · simpa only [show (2:ℝ)*(6/25) = 12/25 by norm_num] using e21
    · exact eqm


abbrev Colors := Matrix (Fin 2) (Fin 2) ℝ

def liftColor (n : ℕ) (R : Colors) : Channels n := fun s t => R s t • (1 : M n)
def cell (Z : Channels n) (i j : Fin n) : Colors := fun s t => Z s t i j
def colorR : Colors := !![3,1;-1,3]
def colorT : Colors := !![3,-1;1,3]

private theorem rot_as_lift : rot n = liftColor n colorR := by
  ext s t : 1
  fin_cases s <;> fin_cases t <;>
    norm_num [rot, liftColor, colorR, ← Algebra.algebraMap_eq_smul_one] <;>
    exact (map_natCast (algebraMap ℝ (M n)) 3).symm

private theorem rotT_as_lift : rotT n = liftColor n colorT := by
  ext s t : 1
  fin_cases s <;> fin_cases t <;>
    norm_num [rotT, liftColor, colorT, ← Algebra.algebraMap_eq_smul_one] <;>
    exact (map_natCast (algebraMap ℝ (M n)) 3).symm

private theorem cell_left (Z : Channels n) (R : Colors) (i j : Fin n) :
    cell (liftColor n R * Z) i j = R * cell Z i j := by
  ext s t
  change (∑ k, (R s k • (1 : M n)) * Z k t) i j = ∑ k, R s k * Z k t i j
  simp [Fin.sum_univ_two]

private theorem cell_right (Z : Channels n) (R : Colors) (i j : Fin n) :
    cell (Z * liftColor n R) i j = cell Z i j * R := by
  ext s t
  change (∑ k, Z s k * (R k t • (1 : M n))) i j = ∑ k, Z s k i j * R k t
  simp [Fin.sum_univ_two, mul_comm]

private theorem cell_smul (Z : Channels n) (a : ℝ) (i j : Fin n) :
    cell (a • Z) i j = a • cell Z i j := rfl

theorem cell_mixL (Z : Channels n) (i j : Fin n) :
    cell (mixL Z) i j = (1/10 : ℝ) • (colorR * cell Z i j * colorT) := by
  rw [mixL, cell_smul, rot_as_lift, rotT_as_lift, cell_right, cell_left]

theorem cell_mixU (Z : Channels n) (i j : Fin n) :
    cell (mixU Z) i j = (1/10 : ℝ) • (colorT * cell Z i j * colorR) := by
  rw [mixU, cell_smul, rot_as_lift, rotT_as_lift, cell_right, cell_left]

private theorem data_lower_cell {A P Q : M n} (h : ChannelData A P Q) (i : Fin n) :
    cell (mixL h.L) i i = (!![0,0;3/4,0] : Colors) := by
  have hd : cell h.L i i = (!![-9/40,-3/40;27/40,9/40] : Colors) := by
    rw [← h.lowerDiag i]
    ext s t
    fin_cases s <;> fin_cases t <;> rfl
  rw [cell_mixL, hd]
  ext s t
  fin_cases s <;> fin_cases t <;>
    norm_num [colorR, colorT, Matrix.mul_apply, Fin.sum_univ_two]

private theorem data_upper_cell {A P Q : M n} (h : ChannelData A P Q) (i : Fin n) :
    cell (mixU h.U) i i 1 0 = 0 := by
  rw [cell_mixU]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num [colorR, colorT, cell]
  linear_combination h.upperDiag i

private theorem index_le {i j : Fin n} {s t : Fin 2}
    (h : indexEquiv n (s,i) ≤ indexEquiv n (t,j)) : i < j ∨ i = j ∧ s ≤ t := by
  change s.val + 2*i.val ≤ t.val + 2*j.val at h
  by_cases hij : i.val < j.val
  · exact .inl hij
  · right
    have hs := s.isLt
    have ht := t.isLt
    refine ⟨Fin.ext (by omega), ?_⟩
    change s.val ≤ t.val
    omega

theorem strict_physical_lower {A P Q : M n} (h : ChannelData A P Q) :
    ∀ a b, a ≤ b → flatten (mixL h.L) a b = 0 := by
  intro a b
  obtain ⟨⟨s,i⟩,rfl⟩ := (indexEquiv n).surjective a
  obtain ⟨⟨t,j⟩,rfl⟩ := (indexEquiv n).surjective b
  intro hab
  rw [flatten_entry]
  change cell (mixL h.L) i j s t = 0
  rcases index_le hab with hij | ⟨rfl,hst⟩
  · have hz : cell h.L i j = 0 := by ext u v; exact h.lower u v hij
    simp [cell_mixL, hz]
  · rw [data_lower_cell h]
    fin_cases s <;> fin_cases t <;> first | rfl | norm_num at hst

theorem physical_upper {A P Q : M n} (h : ChannelData A P Q) :
    (flatten (mixU h.U)).IsUpperTriangular := by
  intro a b
  obtain ⟨⟨s,i⟩,rfl⟩ := (indexEquiv n).surjective a
  obtain ⟨⟨t,j⟩,rfl⟩ := (indexEquiv n).surjective b
  intro hab
  rw [flatten_entry]
  change cell (mixU h.U) i j s t = 0
  rcases index_le (le_of_lt hab) with hji | ⟨rfl,hts⟩
  · have hz : cell h.U i j = 0 := by ext u v; exact h.upper u v hji
    simp [cell_mixU, hz]
  · have hne : t ≠ s := by
      intro he
      subst t
      exact (lt_irrefl _ hab)
    have hlt := lt_of_le_of_ne hts hne
    have hs : s = 1 := Fin.ext (by
      have := s.isLt
      change t.val < s.val at hlt
      change s.val = 1
      omega)
    have ht : t = 0 := Fin.ext (by
      change t.val < s.val at hlt
      rw [hs] at hlt
      change t.val < 1 at hlt
      change t.val = 0
      omega)
    subst s
    subst t
    exact data_upper_cell h _

theorem coupled_skew {A : M n} (ha : A.transpose = -A) :
    (flatten (coupled A)).transpose = -flatten (coupled A) := by
  ext a b
  obtain ⟨⟨s,i⟩,rfl⟩ := (indexEquiv n).surjective a
  obtain ⟨⟨t,j⟩,rfl⟩ := (indexEquiv n).surjective b
  have hij : A j i = -A i j := congrFun (congrFun ha i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, flatten_entry]
  fin_cases s <;> fin_cases t <;>
    simp [coupled, hij, Matrix.one_apply, eq_comm] <;> split <;> norm_num


private theorem eq_by_cell {Z W : Channels n} (h : ∀ i j, cell Z i j = cell W i j) : Z = W := by
  ext s t i j
  exact congrFun (congrFun (h i j) s) t

private theorem cell_lift (R : Colors) (i j : Fin n) :
    cell (liftColor n R) i j = if i = j then R else 0 := by
  ext s t
  by_cases h : i = j <;> simp [cell, liftColor, h]

private theorem cell_one (i j : Fin n) :
    cell (1 : Channels n) i j = if i = j then 1 else 0 := by
  ext s t
  by_cases h : i = j <;> by_cases hst : s = t <;> simp [cell, Matrix.one_apply, h, hst]

theorem rotT_rot (n : ℕ) : rotT n * rot n = (10 : ℝ) • 1 := by
  apply eq_by_cell
  intro i j
  rw [rotT_as_lift, rot_as_lift, cell_left, cell_lift, cell_smul, cell_one]
  by_cases h : i = j
  · simp only [h, if_true]
    ext s t
    fin_cases s <;> fin_cases t <;> norm_num [colorT, colorR, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [h]

theorem rot_rotT (n : ℕ) : rot n * rotT n = (10 : ℝ) • 1 := by
  apply eq_by_cell
  intro i j
  rw [rotT_as_lift, rot_as_lift, cell_left, cell_lift, cell_smul, cell_one]
  by_cases h : i = j
  · simp only [h, if_true]
    ext s t
    fin_cases s <;> fin_cases t <;> norm_num [colorT, colorR, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [h]

private theorem factor_coupled (A : M n) :
    1 + coupled A = (1/8 : ℝ) •
      (rot n * diagonal ![1+A,1-A] * rot n) := by
  apply eq_by_cell
  intro i j
  rw [rot_as_lift, cell_smul, cell_right, cell_left]
  ext s t
  fin_cases s <;> fin_cases t <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    by_cases he : i = j <;>
    norm_num [cell,coupled,colorR,Matrix.one_apply,Matrix.diagonal, he] <;> ring

private theorem untwist_target (n : ℕ) :
    (1/8 : ℝ) • (rot n *
      (!![(16/25 : ℝ) • (1 : M n), (-12/25 : ℝ) • (1 : M n);
        (12/25 : ℝ) • (1 : M n), (16/25 : ℝ) • (1 : M n)] : Channels n) * rot n) = 1 := by
  apply eq_by_cell
  intro i j
  rw [rot_as_lift, cell_smul, cell_right, cell_left, cell_one]
  ext s t
  fin_cases s <;> fin_cases t <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    by_cases he : i = j <;>
    norm_num [cell,colorR,Matrix.one_apply, he]

theorem gauge_equation {A P Q : M n} (h : ChannelData A P Q) :
    flatten (mixL h.L) * (1 + flatten (coupled A)) +
      (1 + flatten (coupled A)) * flatten (mixU h.U) = 1 := by
  have key (B : Channels n) : rotT n * (rot n * B) = (10:ℝ) • B := by
    rw [← Matrix.mul_assoc, rotT_rot, Matrix.smul_mul, Matrix.one_mul]
  have key' (B : Channels n) : rot n * (rotT n * B) = (10:ℝ) • B := by
    rw [← Matrix.mul_assoc, rot_rotT, Matrix.smul_mul, Matrix.one_mul]
  have eqn : mixL h.L * (1+coupled A) + (1+coupled A)*mixU h.U =
      (1/8 : ℝ) • (rot n * (h.L * diagonal ![1+A,1-A] +
        diagonal ![1+A,1-A] * h.U) * rot n) := by
    rw [factor_coupled, mixL, mixU]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, key, key',
      smul_smul, Matrix.mul_add, Matrix.add_mul, smul_add]
    norm_num
  rw [h.equation, untwist_target] at eqn
  simpa only [map_add, map_one, map_mul] using congrArg flatten eqn


open scoped Matrix.Norms.L2Operator

/-- Lower spectral-norm bound for the extracted channel, before passing to the physical matrix. -/
theorem compression_growth [NeZero n] {A P Q : M n} (h : ChannelData A P Q) :
    (87/200 : ℝ) * ‖Q * P⁻¹‖ - 6/25 ≤ ‖h.L 1 0‖ := by
  have bound := norm_sub_le (h.L 1 0) ((6/25 : ℝ) • (1 : M n))
  rw [h.compression, add_sub_cancel_left] at bound
  rw [norm_smul, norm_smul, norm_one, mul_one] at bound
  norm_num at bound
  rw [h.compression]
  linarith

end MO387302.Gauge

namespace MO387302

open Matrix Gauge

private theorem diag_tri_prod {n : ℕ} {X Y : M n} (hX : X.IsLowerTriangular)
    (hY : Y.IsLowerTriangular) (i : Fin n) : (X*Y) i i = X i i * Y i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · rw [hY (show j < i from h),mul_zero]
    · rw [hX (show i < j from h),zero_mul]
  · simp

/-- Common diagonal triangular factors for the two transposed channels. -/
structure Factors {n : ℕ} (B T A : M n) where
  P : M n
  Q : M n
  d : Fin n → ℝ
  pu : IsUnit P
  qu : IsUnit Q
  du : IsUnit (diagonal d)
  pl : P.IsLowerTriangular
  ql : Q.IsLowerTriangular
  pd : ∀ i, P i i = 1
  qd : ∀ i, Q i i = 1
  plus : 1+A = P*(diagonal d*Q.transpose)
  minus : 1-A = Q*(diagonal d*P.transpose)
  ratio : Q*P⁻¹ = T*B*T⁻¹

theorem exists_factors {n : ℕ} (B T A : M n) (hB : B.IsLowerTriangular)
    (hBd : ∀ i, B i i = 1) (hT : T.IsLowerTriangular) (htu : IsUnit T)
    (hplus : 1+A=T*B.transpose*T.transpose) (hminus : 1-A=T*B*T.transpose) :
    Nonempty (Factors B T A) := by
  classical
  let d := fun i ↦ T i i ^ 2
  let r := fun i ↦ (T i i)⁻¹
  let R : M n := diagonal r
  have hdiag : ∀ i, T i i ≠ 0 := by
    have hh := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det T).mp htu)
    rw [det_of_isLowerTriangular T hT, Finset.prod_ne_zero_iff] at hh
    exact fun i ↦ hh i (Finset.mem_univ i)
  have hbu : IsUnit B := by
    rw [isUnit_iff_isUnit_det,det_of_isLowerTriangular B hB]
    simp [hBd]
  have hru : IsUnit R := by
    rw [isUnit_iff_isUnit_det,det_diagonal,isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (hdiag i)
  have hdu : IsUnit (diagonal d) := by
    rw [isUnit_iff_isUnit_det,det_diagonal,isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hdiag i)
  have hr : R.IsLowerTriangular := blockTriangular_diagonal r
  have hrT : R.transpose=R := diagonal_transpose _
  have hid : R * (diagonal d * R) = 1 := by
    rw [show R = diagonal r from rfl, diagonal_mul_diagonal, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext i
    simp [d,r,pow_two,hdiag]
  have pdiag (i : Fin n) : (T*R) i i = 1 := by
    rw [diag_tri_prod hT hr]
    simp [R,r,hdiag]
  let _ : Invertible R := hru.invertible
  refine ⟨⟨T*R,T*B*R,d,htu.mul hru,(htu.mul hbu).mul hru,hdu,
    hT.mul hr,(hT.mul hB).mul hr,pdiag,?_,?_,?_,?_⟩⟩
  · intro i
    rw [diag_tri_prod (hT.mul hB) hr,diag_tri_prod hT hB,hBd,mul_one]
    simp [R,r,hdiag]
  · rw [hplus, transpose_mul, transpose_mul, hrT]
    calc
      T*B.transpose*T.transpose = T*(1*(B.transpose*T.transpose)) := by simp [mul_assoc]
      _ = T*((R*(diagonal d*R))*(B.transpose*T.transpose)) := by rw [hid]
      _ = _ := by simp only [Matrix.mul_assoc]
  · rw [hminus, transpose_mul, hrT]
    calc
      T*B*T.transpose = T*B*(1*T.transpose) := by simp
      _ = T*B*((R*(diagonal d*R))*T.transpose) := by rw [hid]
      _ = _ := by simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_inv_cancel_right_of_invertible]

end MO387302

namespace MO387302

open Matrix Gauge
open scoped Matrix.Norms.L2Operator

/-- Complementary transposed factors from a congruence of the symmetric part. -/
theorem from_amplifier {n : ℕ} (B : M n) (hB : B.IsLowerTriangular) (hBd : ∀ i, B i i = 1)
    (hpd : (symM B).PosDef)
    (hsector : ∀ T, T * symM B * T.transpose = 1 → ‖T * skewM B * T.transpose‖ < 1/2) :
    ∃ (T A : M n), IsUnit T ∧ T * symM B * T.transpose = 1 ∧
      A.transpose = -A ∧ ‖A‖ < 1/2 ∧ 1-A = T*B*T.transpose ∧ Nonempty (Factors B T A) := by
  obtain ⟨T,hT,ht,hw⟩ := exists_lower_whitening hpd
  let A := -(T * skewM B * T.transpose)
  have ha : A.transpose = -A := by
    have hh : (skewM B).transpose = -(skewM B) := by
      simp only [skewM,transpose_smul,transpose_sub,transpose_transpose]
      module
    simp [A,transpose_mul,hh,Matrix.mul_assoc]
  have hp : 1+A = T*B.transpose*T.transpose := by
    calc
      1+A = T*(symM B-skewM B)*T.transpose := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hw]
        rfl
      _ = _ := by
        have hB' : symM B-skewM B=B.transpose := by unfold symM skewM; module
        rw [hB']
  have hm : 1-A = T*B*T.transpose := by
    calc
      1-A = T*(symM B+skewM B)*T.transpose := by
        simp only [Matrix.mul_add,Matrix.add_mul,hw,A,sub_neg_eq_add]
      _ = _ := by rw [← matrix_eq_symM_add_skewM B]
  refine ⟨T,A,ht,hw,ha,?_,hm,exists_factors B T A hB hBd hT ht hp hm⟩
  simpa only [A,norm_neg] using hsector T hw

theorem dimension_growth (k : ℕ) :
    let n := 2 ^ (k^2)
    ((n*n*n*2 : ℕ) : ℝ) = 2*(2:ℝ)^(3*k^2) := by
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [show 3*k^2 = k^2 + k^2 + k^2 by omega, pow_add,pow_add]
  ring

end MO387302

namespace MO387302

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-- Left multiplication by the identity minus a real skew matrix expands every vector. -/
theorem skew_expands {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (ha : A.transpose = -A) (v : EuclideanSpace ℝ I) :
    ‖v‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) (1-A) v‖ := by
  have hx : ⟪v, toEuclideanCLM (𝕜 := ℝ) A v⟫ = 0 := by
    rw [inner_toEuclideanCLM]
    have he := congrArg (fun M : Matrix I I ℝ ↦ v.ofLp ⬝ᵥ M *ᵥ v.ofLp) ha
    simp only [mulVec_transpose, neg_mulVec, dotProduct_neg] at he
    rw [dotProduct_comm v.ofLp (v.ofLp ᵥ* A), ← dotProduct_mulVec] at he
    linarith
  rw [map_sub, map_one, _root_.sub_apply, one_apply_eq_self]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_sub_sq_real, hx]
    nlinarith [sq_nonneg ‖(toEuclideanCLM (𝕜 := ℝ) A) v‖]

theorem matrix_skew_mul_expands {I : Type*} [Fintype I] [DecidableEq I]
    (A H : Matrix I I ℝ) (ha : A.transpose = -A) : ‖H‖ ≤ ‖(1-A)*H‖ := by
  rw [cstar_norm_def H]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply (skew_expands A ha (toEuclideanCLM (𝕜 := ℝ) H v)).trans
  have he := (toEuclideanCLM (𝕜 := ℝ) ((1-A)*H)).le_opNorm v
  change ‖toEuclideanCLM (𝕜 := ℝ) ((1-A)*H) v‖ ≤ ‖(1-A)*H‖ * ‖v‖ at he
  rw [map_mul, mul_apply_eq_comp] at he
  exact he

/-- The quotient of the two coupled lower factors has norm at least that of the symmetric
form before triangular whitening. -/
theorem distortion_lower {n : ℕ} (B G T A : Matrix (Fin n) (Fin n) ℝ)
    (ht : IsUnit T) (hw : T*G*T.transpose=1) (hminus : 1-A=T*B*T.transpose)
    (ha : A.transpose=-A) : ‖G‖ ≤ ‖T*B*T⁻¹‖ := by
  have ht' := (isUnit_iff_isUnit_det _).mp ht
  have hi : T⁻¹*T = 1 := T.nonsing_inv_mul ht'
  have hit : T.transpose*T⁻¹.transpose=1 := by
    rw [← transpose_mul, hi, transpose_one]
  have hG : G = T⁻¹*T⁻¹.transpose := calc
    G = (T⁻¹*T)*G*(T.transpose*T⁻¹.transpose) := by rw [hi, hit, one_mul, mul_one]
    _ = T⁻¹*(T*G*T.transpose)*T⁻¹.transpose := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hw, mul_one]
  have hq : (1-A)*(T⁻¹.transpose*T⁻¹) = T*B*T⁻¹ := by
    rw [hminus, ← Matrix.mul_assoc, Matrix.mul_assoc (T*B), hit, mul_one]
  have hnorm : ‖T⁻¹*T⁻¹.transpose‖ = ‖T⁻¹.transpose*T⁻¹‖ := by
    let D := T⁻¹
    have h := l2_opNorm_conjTranspose_mul_self D.transpose
    have h' := l2_opNorm_conjTranspose_mul_self D
    have hT : ‖D.transpose‖ = ‖D‖ := l2_opNorm_conjTranspose D
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, hT] at h h'
    exact h.trans h'.symm
  rw [hG, hnorm, ← hq]
  exact matrix_skew_mul_expands A _ ha

end MO387302

namespace MO387302.Gauge
open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

private def includeColor (n : ℕ) (s : Fin 2) : Matrix (Fin (n*2)) (Fin n) ℝ :=
  fun a i => if a = indexEquiv n (s,i) then 1 else 0

private theorem include_left {m : ℕ} (s : Fin 2) (A : Matrix (Fin (n*2)) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) :
    ((includeColor n s).transpose * A) i j = A (indexEquiv n (s,i)) j := by
  simp [Matrix.mul_apply, includeColor, Matrix.transpose_apply, ite_mul]

private theorem include_right {m : ℕ} (s : Fin 2) (A : Matrix (Fin m) (Fin (n*2)) ℝ)
    (i : Fin m) (j : Fin n) :
    (A * includeColor n s) i j = A i (indexEquiv n (s,j)) := by
  simp [Matrix.mul_apply, includeColor, mul_ite]

private theorem include_gram (s : Fin 2) :
    (includeColor n s).transpose * includeColor n s = 1 := by
  ext i j
  rw [include_left]
  simp [includeColor, Matrix.one_apply]

private theorem include_norm [NeZero n] (s : Fin 2) : ‖includeColor n s‖ = 1 := by
  have e := Matrix.l2_opNorm_conjTranspose_mul_self (includeColor n s)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, include_gram, norm_one] at e
  nlinarith [norm_nonneg (includeColor n s)]

private theorem compress (Z : Channels n) (s t : Fin 2) :
    (includeColor n s).transpose * flatten Z * includeColor n t = Z s t := by
  ext i j
  rw [include_right, include_left, flatten_entry]

private theorem norm_compress [NeZero n] (Z : Channels n) (s t : Fin 2) :
    ‖Z s t‖ ≤ ‖flatten Z‖ := by
  rw [← compress Z s t]
  calc
    _ ≤ ‖(includeColor n s).transpose * flatten Z‖ * ‖includeColor n t‖ :=
      Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(includeColor n s).transpose‖ * ‖flatten Z‖) * ‖includeColor n t‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = _ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose,
        include_norm, include_norm, one_mul, mul_one]

private theorem flatten_rot_transpose :
    (flatten (rot n)).transpose = flatten (rotT n) := by
  ext a b
  obtain ⟨⟨s,i⟩,rfl⟩ := (indexEquiv n).surjective a
  obtain ⟨⟨t,j⟩,rfl⟩ := (indexEquiv n).surjective b
  simp only [Matrix.transpose_apply, flatten_entry]
  fin_cases s <;> fin_cases t <;>
    norm_num [rot, rotT, Matrix.one_apply, Matrix.ofNat_apply, eq_comm]

private theorem inverse_mix (Z : Channels n) :
    (1/10 : ℝ) • (rotT n * mixL Z * rot n) = Z := by
  have f := rotT_rot n
  calc
    _ = (1/10 * (1/10) : ℝ) • ((rotT n * rot n) * Z * (rotT n * rot n)) := by
      simp only [mixL, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    _ = Z := by
      rw [f]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      norm_num

/-- Compression between the two orthogonal colour channels in the physical interleaving. -/
theorem compression_norm_le [NeZero n] (Z : Channels n) : ‖Z 1 0‖ ≤ ‖flatten (mixL Z)‖ := by
  have gram : flatten (rotT n) * flatten (rot n) = (10 : ℝ) • (1 : M (n*2)) := by
    simpa only [map_smul, map_mul, map_one] using congrArg flatten (rotT_rot n)
  have E := Matrix.l2_opNorm_conjTranspose_mul_self (flatten (rot n))
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, flatten_rot_transpose, gram, norm_smul, norm_one,
    mul_one] at E
  norm_num at E
  have te : ‖flatten (rotT n)‖ = ‖flatten (rot n)‖ := by
    rw [← flatten_rot_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.l2_opNorm_conjTranspose]
  have back : flatten Z = (1/10 : ℝ) • (flatten (rotT n) * flatten (mixL Z) * flatten (rot n)) := by
    simpa only [map_smul, map_mul] using congrArg flatten (inverse_mix Z).symm
  apply (norm_compress Z 1 0).trans
  calc
    ‖flatten Z‖ = (1/10 : ℝ) * ‖flatten (rotT n) * flatten (mixL Z) * flatten (rot n)‖ := by
      rw [back, norm_smul]; norm_num
    _ ≤ (1/10 : ℝ) * ((‖flatten (rotT n)‖ * ‖flatten (mixL Z)‖) * ‖flatten (rot n)‖) := by
      gcongr
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
        (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ = ‖flatten (mixL Z)‖ := by
      rw [te]
      linear_combination -(1/10 : ℝ) * ‖flatten (mixL Z)‖ * E

end MO387302.Gauge

namespace MO387302.Gauge

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

private def twice {n : ℕ} (B : M n) : Channels n := !![B,0;0,B]

private theorem norm_twice {n : ℕ} (B : M n) : ‖flatten (twice B)‖ ≤ ‖B‖ := by
  have he : flatten (twice B) =
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ B).submatrix (indexEquiv n).symm (indexEquiv n).symm := by
    ext i j
    obtain ⟨⟨s,i⟩,rfl⟩ := (indexEquiv n).surjective i
    obtain ⟨⟨t,j⟩,rfl⟩ := (indexEquiv n).surjective j
    simp only [flatten_entry, submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply]
    fin_cases s <;> fin_cases t <;> simp [twice]
  rw [he, MO387302.norm_submatrix_equiv_eq]
  exact MO387302.norm_one_kronecker_le B

private def channelAdj {n : ℕ} (Z : Channels n) : Channels n := fun s t ↦ (Z t s).transpose

private theorem flatten_channelAdj {n : ℕ} (Z : Channels n) :
    (flatten Z).transpose = flatten (channelAdj Z) := by
  ext i j
  obtain ⟨⟨s,i⟩,rfl⟩ := (indexEquiv n).surjective i
  obtain ⟨⟨t,j⟩,rfl⟩ := (indexEquiv n).surjective j
  simp [channelAdj]

private theorem coupled_gram {n : ℕ} (A : M n) (hs : A.transpose = -A) :
    channelAdj (coupled A) * coupled A =
      (9/16 : ℝ) • (1 : Channels n) + (25/16 : ℝ) • twice (A.transpose*A) := by
  apply Matrix.ext
  intro s t
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases s <;> fin_cases t <;>
    simp [channelAdj, coupled, twice, hs,
      smul_smul] <;> module

theorem coupled_norm_lt_one {n : ℕ} [NeZero n] (A : M n) (hs : A.transpose = -A)
    (hn : ‖A‖ < 1/2) : ‖flatten (coupled A)‖ < 1 := by
  let Z := flatten (coupled A)
  have hgram : Z.transpose * Z =
      (9/16:ℝ) • (1 : M (n*2)) + (25/16:ℝ) • flatten (twice (A.transpose*A)) := by
    rw [show Z.transpose = flatten (channelAdj (coupled A)) from flatten_channelAdj _,
      show Z = flatten (coupled A) from rfl, ← map_mul, coupled_gram A hs]
    simp
  have hzz : ‖Z.transpose*Z‖ = ‖Z‖^2 := by
    simpa only [conjTranspose_eq_transpose_of_trivial, pow_two] using l2_opNorm_conjTranspose_mul_self Z
  have hAA : ‖A.transpose*A‖ = ‖A‖^2 := by
    simpa only [conjTranspose_eq_transpose_of_trivial, pow_two] using l2_opNorm_conjTranspose_mul_self A
  have hb := norm_twice (A.transpose*A)
  rw [hAA] at hb
  have hle : ‖Z‖^2 ≤ 9/16 + (25/16:ℝ)*‖A‖^2 := calc
    ‖Z‖^2 = ‖Z.transpose*Z‖ := hzz.symm
    _ ≤ ‖(9/16:ℝ)•(1 : M (n*2))‖ + ‖(25/16:ℝ)•flatten (twice (A.transpose*A))‖ := by
      rw [hgram]; exact norm_add_le _ _
    _ ≤ _ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 9/16),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 25/16), norm_one, mul_one]
      linarith
  have hsmall := (sq_lt_sq₀ (norm_nonneg A) (by norm_num : (0:ℝ) ≤ 1/2)).2 hn
  change ‖Z‖ < 1
  nlinarith [sq_nonneg (‖Z‖-1)]

end MO387302.Gauge

open Matrix MO387302 MO387302.Gauge
open scoped Matrix.Norms.L2Operator

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_387302.main) := by
  rintro ⟨c,hc⟩
  obtain ⟨k,hk,hgrow⟩ := exists_growth_index c
  let w := 2^(k^2)
  let n := w*w*w
  have hwpos : 0 < w := by dsimp [w]; positivity
  have hnpos : 0 < n := by dsimp [n]; positivity
  have : NeZero n := ⟨hnpos.ne'⟩
  obtain ⟨B,hB,hd,hpd,hsector,hsize⟩ := exists_finite_amplifier k hk
  obtain ⟨T,A,ht,hw,hs,hn,hm,⟨F⟩⟩ := from_amplifier B hB hd hpd hsector
  obtain ⟨Q⟩ := make_channels A F.P F.Q F.d F.pu F.qu F.du F.pl F.ql F.pd F.qd F.plus F.minus
  have hratio := distortion_lower B (symM B) T A ht hw hm hs
  rw [← F.ratio] at hratio
  have hcg := @compression_growth n inferInstance A F.P F.Q Q
  have hcm := @compression_norm_le n inferInstance Q.L
  have hcn := @coupled_norm_lt_one n inferInstance A hs hn
  have h := hc (n*2) (by omega)
    (flatten (coupled A)) (flatten (mixL Q.L)) (flatten (mixU Q.U))
    (coupled_skew hs) hcn (strict_physical_lower Q) (fun _ _ hij ↦ physical_upper Q hij)
    (gauge_equation Q)
  change ‖flatten (mixL Q.L)‖ + ‖flatten (mixU Q.U)‖ ≤ c*Real.log ((n*2:ℕ):ℝ) at h
  rw [← dimension_growth k] at hgrow
  change c*Real.log ((n*2:ℕ):ℝ) < (87/200:ℝ)*(1+(k:ℝ)/64)^3-6/25 at hgrow
  linarith [norm_nonneg (flatten (mixU Q.U))]
