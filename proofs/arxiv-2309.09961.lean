import OMAStatements.S_arxiv_2309_09961

section
open OMA.S_arxiv_2309_09961
noncomputable def clipG (x : ℝ) := max (-1) (min 1 x)
end

section
open OMA.S_arxiv_2309_09961
lemma clipG_mono : Monotone clipG := fun _ _ h => max_le_max_left _ (min_le_min_left _ h)
end

section
open OMA.S_arxiv_2309_09961
lemma clipG_lip (x y : ℝ) : |clipG x - clipG y| ≤ |x-y| := by
  unfold clipG
  grind [abs_le, abs_of_nonneg, abs_of_nonpos, max_def, min_def]
end

open OMA.S_arxiv_2309_09961

section
open OMA.S_arxiv_2309_09961
lemma fin1_sum (h : Fin 1 → ℝ) : (∑ i, h i) = h 0 := by
  simp
end

open OMA.S_arxiv_2309_09961

section
open OMA.S_arxiv_2309_09961
lemma fin3_vec_sum (a b : ℝ) : (∑ i, ![a, b, a] i) = 2 * a + b := by
  norm_num [Fin.sum_univ_succ]
  ring
end

section
open OMA.S_arxiv_2309_09961
end

open OMA.S_arxiv_2309_09961

section
open OMA.S_arxiv_2309_09961
end

section
open OMA.S_arxiv_2309_09961
end

open OMA.S_arxiv_2309_09961

section
open OMA.S_arxiv_2309_09961
noncomputable def hubF (x : ℝ) := ∫ u in (0:ℝ)..x, clipG u
end

section
open OMA.S_arxiv_2309_09961
lemma hubDer (x : ℝ) : HasDerivAt hubF (clipG x) x := by
  have hc : Continuous clipG := by unfold clipG; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
end

section
open OMA.S_arxiv_2309_09961
lemma hubConv : ConvexOn ℝ Set.univ hubF := by
  have hd : Differentiable ℝ hubF := fun x => (hubDer x).differentiableAt
  apply MonotoneOn.convexOn_of_deriv (convex_univ) hd.continuous.continuousOn hd.differentiableOn
  intro x _ y _ h
  simpa only [(hubDer _).deriv] using clipG_mono h
end

lemma tri_numeric (a b : ℝ) (h : 8 ≤ 2*a+b) (hQ : (a-1)^2*(b-1)<1) (hs : 3/2 ≤ a) (hL : 2 ≤ a → a-2 < b) : False := by
  by_cases hc : a ≤ 10/3
  · have h1 : 0 ≤ -a^2+4*a-2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hc)]
    nlinarith [mul_nonneg h1 (show 0 ≤ 2*a-3 by linarith), mul_nonneg (sq_nonneg (a-1)) (show 0 ≤ b-1-(7-2*a) by linarith)]
  · have hb := hL (by linarith)
    have h2 : 5 ≤ (a-1)^2 := by nlinarith [sq_nonneg (a-10/3)]
    nlinarith [mul_nonneg (show 0 ≤ (a-1)^2-5 by linarith) (show 0 ≤ b-1 by linarith)]

section
open OMA.S_arxiv_2309_09961
lemma hubF_zero : hubF 0 = 0 := by
  simp [hubF]
end

lemma descent_strict {n t : ℕ} {h : Fin t → ℝ} (hs : Straightforward h) (hh : 0 < ∑ i,h i) {f : E n → ℝ} (hf : IsSmoothConvex 1 f) (x z : E n) (hz : gradient f z = 0) (hx : 0 < f x - f z) : f (gdIter f 1 h x t) < f x := by
  obtain ⟨d,hd,H⟩ := hs
  let D := max (max ‖x-z‖ ((f x-f z)/d)) 1
  have h1 : 1 ≤ D := le_max_right ..
  have h2 : ‖x-z‖ ≤ D := le_trans (le_max_left ..) (le_max_left ..)
  have h3 : (f x-f z)/d ≤ D := le_trans (le_max_right ..) (le_max_left ..)
  have hp : 0 < D := by linarith
  have h4 := (div_le_iff₀ hd).mp h3
  have hb := H 1 D one_pos hp (f x-f z) ⟨hx.le, by nlinarith [mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr h1)) hd.le]⟩ n f x z hf h2 le_rfl hz
  have : 0 < (∑ i,h i)/(1*D^2)*(f x-f z)^2 := by positivity
  linarith

noncomputable def eVec (u : ℝ) : E 1 := WithLp.toLp 2 (fun _ => u)

lemma eVec_apply (u : ℝ) : eVec u 0 = u := rfl

section
open OMA.S_arxiv_2309_09961
end

section
open OMA.S_arxiv_2309_09961
lemma clipG_neg (x : ℝ) : clipG (-x) = -clipG x := by unfold clipG; grind
end

section
open OMA.S_arxiv_2309_09961
lemma hubF_neg (x : ℝ) : hubF (-x) = hubF x := by
  have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := x) clipG
  simp only [clipG_neg, intervalIntegral.integral_neg, neg_zero] at h
  unfold hubF
  rw [intervalIntegral.integral_symm, ← h, neg_neg]
end

section
open OMA.S_arxiv_2309_09961
lemma hubStrict : StrictMonoOn hubF (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun x _ => (hubDer x).continuousAt.continuousWithinAt)
  intro x hx
  rw [(hubDer _).deriv]
  simp at hx
  unfold clipG
  exact lt_of_lt_of_le (lt_min (by norm_num) hx) (le_max_right _ _)
end

lemma scalarGrad {f g : ℝ → ℝ} (H : ∀ u, HasDerivAt f (g u) u) (x : E 1) : HasGradientAt (fun y : E 1 => f (y 0)) (eVec (g (x 0))) x := by
  let p : E 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hd := (H (x 0)).comp_hasFDerivAt x p.hasFDerivAt
  apply hd.congr_fderiv
  ext y
  simp [p, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, eVec, mul_comm]

section
open OMA.S_arxiv_2309_09961
noncomputable def hubStep (s x : ℝ) := x - s * clipG x
end

section
open OMA.S_arxiv_2309_09961
lemma hubStep_hi (s x : ℝ) (hx : 1 ≤ x) : hubStep s x = x-s := by simp [hubStep,clipG,min_eq_left hx]
end

section
open OMA.S_arxiv_2309_09961
lemma hubStep_lo (s x : ℝ) (hx : x ≤ -1) : hubStep s x = x+s := by
  have h : x ≤ 1 := by linarith
  simp [hubStep,clipG,min_eq_right h,max_eq_left hx]
end

section
open OMA.S_arxiv_2309_09961
lemma hubUpperTest {a b : ℝ} (h : 8 ≤ 2*a+b) (hu : 2*a+2 ≤ b) : ∃ x : ℝ, 0 < x ∧ hubF x ≤ hubF (hubStep a (hubStep b (hubStep a x))) := by
  let x := max 1 (a+1)
  have h1 : 1 ≤ x := le_max_left ..
  have h2 : 1 ≤ x-a := by dsimp [x]; grind
  have h3 : x-a-b ≤ -1 := by dsimp [x]; grind
  refine ⟨x, by linarith, ?_⟩
  rw [hubStep_hi _ _ h1,hubStep_hi _ _ h2,hubStep_lo _ _ h3, ← hubF_neg (x-a-b+a)]
  have hh : x ≤ -(x-a-b+a) := by dsimp [x]; grind
  exact hubStrict.monotoneOn (by change 0 ≤ x; linarith) (by rw [Set.mem_Ici]; linarith) hh
end

lemma eNorm (x : E 1) : ‖x‖ = |x 0| := by
  have h := EuclideanSpace.norm_sq_eq x
  simp [Real.norm_eq_abs] at h
  nlinarith [norm_nonneg x,abs_nonneg (x 0),sq_abs (x 0)]

lemma scalarSmooth {f g : ℝ → ℝ} (H : ∀ u, HasDerivAt f (g u) u) (hc : ConvexOn ℝ Set.univ f) (hl : ∀ x y, |g x-g y| ≤ |x-y|) : IsSmoothConvex 1 (fun x : E 1 => f (x 0)) := by
  refine ⟨⟨convex_univ, ?_⟩, fun x => (scalarGrad H x).hasFDerivAt.differentiableAt, ?_⟩
  · intro x hx y hy a b ha hb hab
    exact hc.2 (Set.mem_univ (x 0)) (Set.mem_univ (y 0)) ha hb hab
  · intro x y
    rw [(scalarGrad H x).gradient,(scalarGrad H y).gradient,eNorm,eNorm,one_mul]
    exact hl (x 0) (y 0)

lemma scalar_coord_step {f g : ℝ → ℝ} (H : ∀ u, HasDerivAt f (g u) u) {t : ℕ} (h : Fin t → ℝ) (x : E 1) (k : ℕ) (hk : k < t) :
    (gdIter (fun y : E 1 => f (y 0)) 1 h x (k+1)) 0 =
    (gdIter (fun y : E 1 => f (y 0)) 1 h x k) 0 - h ⟨k,hk⟩ * g ((gdIter (fun y : E 1 => f (y 0)) 1 h x k) 0) := by
  rw [gdIter, dif_pos hk, div_one, (scalarGrad H _).gradient]
  rfl

lemma scalar_descent {f g : ℝ → ℝ} (H : ∀ u, HasDerivAt f (g u) u) (hc : ConvexOn ℝ Set.univ f) (hl : ∀ x y, |g x-g y| ≤ |x-y|) (hz : g 0 = 0) {t : ℕ} {h : Fin t → ℝ} (hs : Straightforward h) (hp : 0 < ∑ i,h i) (x : ℝ) (hx : f 0 < f x) : f ((gdIter (fun y : E 1 => f (y 0)) 1 h (eVec x) t) 0) < f x := by
  apply descent_strict hs hp (scalarSmooth H hc hl) (eVec x) (eVec 0)
  · rw [(scalarGrad H _).gradient, eVec_apply, hz]; rfl
  · exact sub_pos.mpr hx

section
open OMA.S_arxiv_2309_09961
lemma hubLowerTest {a b : ℝ} (ha : 2 ≤ a) (hb : 0 ≤ b) (hl : b ≤ a-2) : hubF 1 ≤ hubF (hubStep a (hubStep b (hubStep a 1))) := by
  rw [hubStep_hi _ _ le_rfl, hubStep_lo _ _ (by linarith : 1-a ≤ -1), hubStep_lo _ _ (by linarith : 1-a+b ≤ -1)]
  exact hubStrict.monotoneOn (by norm_num : (1:ℝ) ∈ Set.Ici 0) (by rw [Set.mem_Ici]; linarith) (by linarith)
end

section
open OMA.S_arxiv_2309_09961
end

section
open OMA.S_arxiv_2309_09961
lemma hubF_pos {x : ℝ} (hx : 0 < x) : 0 < hubF x := by
  rw [← hubF_zero]
  exact hubStrict (by simp) hx.le hx
end

section
open OMA.S_arxiv_2309_09961
lemma hub_iter3 (a b x : ℝ) :
  (gdIter (fun y : E 1 => hubF (y 0)) 1 ![a,b,a] (eVec x) 3) 0 = hubStep a (hubStep b (hubStep a x)) := by
  rw [scalar_coord_step hubDer _ _ 2 (by decide), scalar_coord_step hubDer _ _ 1 (by decide), scalar_coord_step hubDer _ _ 0 (by decide)]
  rfl
end

section
open OMA.S_arxiv_2309_09961
lemma hub_strict3 (a b : ℝ) (hs : Straightforward ![a,b,a]) (hp : 0 < 2*a+b) (x : ℝ) (hx : 0 < x) :
  hubF (hubStep a (hubStep b (hubStep a x))) < hubF x := by
  have hsum : 0 < ∑ i : Fin 3, ![a,b,a] i := (fin3_vec_sum a b).symm ▸ hp
  rw [← hub_iter3]
  exact scalar_descent hubDer hubConv clipG_lip (by norm_num [clipG]) hs hsum x (hubStrict (by simp) hx.le hx)
end

noncomputable def sqCost (x : ℝ) := x^2 / 2

section
open OMA.S_arxiv_2309_09961
lemma hub_iter1 (a x : ℝ) :
  (gdIter (fun y : E 1 => hubF (y 0)) 1 ![a] (eVec x) 1) 0 = hubStep a x := by
  rw [scalar_coord_step hubDer _ _ 0 (by decide)]
  rfl
end

lemma sqDer (x : ℝ) : HasDerivAt sqCost x x := by
  have H := ((hasDerivAt_id x).pow 2).div_const 2
  change HasDerivAt sqCost ((2:ℝ)*x^1*1/2) x at H
  convert H using 1 <;> ring

lemma sqConv : ConvexOn ℝ Set.univ sqCost := by
  apply MonotoneOn.convexOn_of_deriv
  · exact convex_univ
  · exact fun x _ => (sqDer x).continuousAt.continuousWithinAt
  · exact fun x _ => (sqDer x).differentiableAt.differentiableWithinAt
  · intro x hx y hy h
    simpa only [(sqDer _).deriv] using h

section
open OMA.S_arxiv_2309_09961
lemma first_pattern_bound (a : ℝ) (hs : Straightforward ![a]) : a < 2 := by
  by_contra! ha
  have hpos : 0 < (∑ i : Fin 1, ![a] i) := by
    rw [show (∑ i : Fin 1, ![a] i) = a by norm_num [Fin.sum_univ_succ]]
    linarith
  have hd := scalar_descent hubDer hubConv clipG_lip (by norm_num [clipG]) hs hpos 1
    (by rw [hubF_zero]; exact hubF_pos (by norm_num))
  rw [hub_iter1] at hd
  rw [hubStep_hi a 1 le_rfl] at hd
  rw [show 1-a = -(a-1) by ring, hubF_neg] at hd
  have hmono := hubStrict.monotoneOn (by norm_num : (1:ℝ) ∈ Set.Ici 0) (by change 0 ≤ a-1; linarith) (by linarith : 1 ≤ a-1)
  linarith
end

section
open OMA.S_arxiv_2309_09961
lemma pattern_first_from_bound :
    ∀ h : Fin 1 → ℝ, Straightforward h → h 0 < 2 := by
  intro h hs
  have heq : h = ![h 0] := by funext i; fin_cases i; rfl
  rw [heq] at hs ⊢
  exact first_pattern_bound (h 0) hs
end

lemma sq_iter3 (a b : ℝ) : (gdIter (fun y : E 1 => sqCost (y 0)) 1 ![a,b,a] (eVec 1) 3) 0 = -((a-1)^2*(b-1)) := by
  rw [scalar_coord_step sqDer _ _ 2 (by decide), scalar_coord_step sqDer _ _ 1 (by decide), scalar_coord_step sqDer _ _ 0 (by decide)]
  change (1-a*1-b*(1-a*1))-a*((1-a*1)-b*(1-a*1)) = _
  ring

lemma sq_bound3 (a b : ℝ) (hs : Straightforward ![a,b,a]) (hp : 0 < 2*a+b) : |(a-1)^2*(b-1)| < 1 := by
  have hh : 0 < ∑ i, ![a,b,a] i := by rwa [fin3_vec_sum]
  have hd := scalar_descent sqDer sqConv (fun _ _ => le_rfl) rfl hs hh 1 (by norm_num [sqCost])
  rw [sq_iter3] at hd
  unfold sqCost at hd
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg ((a-1)^2*(b-1)-1), sq_nonneg ((a-1)^2*(b-1)+1)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09961.main := by
  constructor
  · intro h hs
    rw [fin1_sum]; exact pattern_first_from_bound h hs
  · intro a b hs
    by_contra! hsum
    have hp : 0 < 2*a+b := by linarith
    have hQ := abs_lt.mp (sq_bound3 a b hs hp)
    have hu : b < 2*a+2 := by
      by_contra! hh
      obtain ⟨x,hx,he⟩ := hubUpperTest hsum hh
      exact (hub_strict3 a b hs hp x hx).not_ge he
    apply tri_numeric a b hsum hQ.2 (by linarith)
    intro ha
    by_contra! hl
    have ht : 1 ≤ (a-1)^2 := by nlinarith [sq_nonneg (a-2)]
    have hb : 0 ≤ b := by
      by_contra! hn
      have hh := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1-b by linarith)
      nlinarith [hQ.1]
    exact (hub_strict3 a b hs hp 1 one_pos).not_ge (hubLowerTest ha hb hl)
