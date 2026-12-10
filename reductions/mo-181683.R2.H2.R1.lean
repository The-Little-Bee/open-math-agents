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

/-!
### Smaller search intervals for the unbounded step

Write L = 4(3d+h)^2(2d+h) and c = (d^4-1)/L. To find the auxiliary
polynomials, take a general homogeneous form of degree k in d,h,c.
For its leading terms put d=1, h=x and c=1/(4(3+x)^2(2+x)). Clear
the denominator and set the first 5, 9 or 13 coefficients to zero
for k=2, 3 or 4 respectively. This gives linear equations. The proofs
below check particular integer choices directly, including the lower
order terms from the omitted -1. Integrality turns the resulting
estimates into bounds on d. See parent_iff_restricted for the reduction.
-/
namespace TailBounds

-- Homogenize in the last two arguments. Substituting the numerator and
-- denominator of c makes the terms of highest degree in d cancel.
/- A quadratic auxiliary integer gives the first subquadratic cutoff. -/
set_option maxHeartbeats 4000000 in
theorem quad_bound (h d c : ℤ) (hh : 2048 < h) (hd : 2 ≤ d)
    (hdh : 2*d < 11*h^2) (eq : d^4-1 = 4*(3*d+h)^2*(2*d+h)*c) :
    d^3 < 4440*h^5 := by
  let F2 (d h n z : ℤ) : ℤ :=
    (309465*d^2 - 130758*d*h + 27815*h^2)*z^2 -
    (21275784*d + 17753796*h)*n*z - 72410112*n^2

  have quad_sandwich (d h : ℤ) (hd : 2 ≤ d) (hh : 1 ≤ h) :
      let z := 4*(3*d+h)^2*(2*d+h)
      let v := F2 d h (d^4-1) z
      0 < v ∧ 4*d^3*v < (17757*h^5 + 1293840*d)*z^2 := by
    have hd0 : 0 < d := by omega
    have hh0 : 0 < h := by omega
    have hp : 0 < 7762392*d^4 - 335232 := by
      have h4 : (1:ℤ)^4 ≤ d^4 := pow_le_pow_left₀ (by norm_num) (by omega) 4
      omega
    dsimp only [F2]
    constructor
    · have hrem : 0 < (309465*d^2 - 130758*d*h + 27815*h^2)*(4*(3*d+h)^2*(2*d+h))^2 -
          (21275784*d + 17753796*h)*(d^4-1)*(4*(3*d+h)^2*(2*d+h)) -
          72410112*(d^4-1)^2 - 216*(7762392*d^4 - 335232) := by
        ring_nf
        positivity
      linarith only [hrem, hp]
    · apply sub_pos.mp
      ring_nf
      positivity

  let z := 4*(3*d+h)^2*(2*d+h)
  have hd0 : 0 < d := by omega
  have hh0 : 0 < h := by omega
  have hz : 0 < z^2 := by unfold z; positivity
  have hv : F2 d h (d^4-1) z = F2 d h c 1 * z^2 := by
    rw [eq]; unfold F2 z; ring
  obtain ⟨hp,hb⟩ := quad_sandwich d h hd (by omega)
  change 0 < F2 d h (d^4-1) z at hp
  change 4*d^3*F2 d h (d^4-1) z < (17757*h^5 + 1293840*d)*z^2 at hb
  rw [hv] at hp hb
  have hg : 1 ≤ F2 d h c 1 := by
    have := pos_of_mul_pos_left hp hz.le
    omega
  have hle := mul_le_mul_of_nonneg_left hg (show 0 ≤ 4*d^3 by positivity)
  rw [← mul_assoc] at hb
  have hlt := lt_of_mul_lt_mul_right hb hz.le
  have hh3 := pow_le_pow_left₀ (show (0:ℤ) ≤ 2048 by decide) hh.le 3
  have hh5 := mul_le_mul_of_nonneg_right hh3 (sq_nonneg h)
  nlinarith only [hle, hlt, hdh, hh5, sq_nonneg h]

/-!
For L = 4(3d+h)^2(2d+h) substitute c = (d^4-1)/L into a homogeneous
cubic in d, h and c. The ten coefficients were chosen so that after
clearing L^3 the homogeneous part of degree twelve has a factor h^9.
This cancels the nine terms with h-exponent below nine. The lower
degrees from the constant -1 are retained in both inequalities below.

The variable z homogenizes the powers of c alone. Evaluating at
(c,z) = (d^4-1,L) therefore clears denominators using integer arithmetic.
-/
set_option maxHeartbeats 8000000 in
theorem cubic_bound (h d c : ℤ) (hh : 1 ≤ h) (hd : 2 ≤ d)
    (eq : d^4-1 = 4*(3*d+h)^2*(2*d+h)*c) :
    d^2 < 133*h^3 ∨ d < 300000000000 := by
  let auxCubic {R : Type} [CommRing R] (h d c z : R) : R :=
    (-284519485632*d^3 + 45124594818*d^2*h - 5453745150*d*h^2
      + 384812105*h^3)*z^3
    + (21809689249932*d^2 + 19855088340840*d*h + 6050977446732*h^2)*c*z^2
    - (94991387268960*d + 54375221611440*h)*c^2*z
    - 25720215109632*c^3

  let cubicDen (h d : ℤ) : ℤ := 4*(3*d+h)^2*(2*d+h)

  -- The integer cubic cannot vanish on a solution, already modulo nine.
  have cubic_ne (h d c : ℤ)
      (eq : d^4-1 = 4*(3*d+h)^2*(2*d+h)*c) :
      auxCubic h d c 1 ≠ 0 := by
    have obs : ∀ a b t : ZMod 9, b^4-1 = 4*(3*b+a)^2*(2*b+a)*t →
        auxCubic a b t 1 ≠ 0 := by
      dsimp only [auxCubic]
      decide +kernel
    intro bad
    have he := congrArg (fun x : ℤ => (x : ZMod 9)) eq
    have hz := congrArg (fun x : ℤ => (x : ZMod 9)) bad
    change ((d^4-1 : ℤ) : ZMod 9) = ((4*(3*d+h)^2*(2*d+h)*c : ℤ) : ZMod 9) at he
    change ((auxCubic h d c 1 : ℤ) : ZMod 9) = ((0 : ℤ) : ZMod 9) at hz
    unfold auxCubic at hz
    push_cast at he hz
    exact obs h d c he hz

  -- Subtracting the displayed nonnegative multiples of d^4-1 leaves
  -- polynomials with positive coefficients in d and h.
  have cubic_upper (h d : ℤ) (hh : 1 ≤ h) (hd : 2 ≤ d) :
      d^6 * auxCubic h d (d^4-1) (cubicDen h d) <
        2307962*h^9*(cubicDen h d)^3 := by
    have hp : 0 < h := by omega
    have dp : 0 < d := by omega
    have h4 : 0 ≤ d^4-1 := sub_nonneg.mpr (one_le_pow₀ (by omega))
    apply sub_pos.mp
    apply lt_of_le_of_lt (show 0 ≤ (d^4-1)*25720215109632*d^6 by positivity)
    apply sub_pos.mp
    unfold auxCubic cubicDen
    ring_nf
    positivity

  have cubic_lower (h d : ℤ) (hh : 1 ≤ h) (hd : 2 ≤ d) :
      -(300000000000*(cubicDen h d)^3) <
        d * auxCubic h d (d^4-1) (cubicDen h d) := by
    have hp : 0 < h := by omega
    have dp : 0 < d := by omega
    have h4 : 0 ≤ d^4-1 := sub_nonneg.mpr (one_le_pow₀ (by omega))
    let t := 6916540528694016*d^5 + 11894292486616320*d^4*h +
      7607243007967680*d^3*h^2 + 2119972640641920*d^2*h^3 +
      217500886445760*d*h^4
    apply sub_pos.mp
    apply lt_of_le_of_lt (show 0 ≤ (d^4-1)*t by unfold t; positivity)
    apply sub_pos.mp
    unfold auxCubic cubicDen t
    ring_nf
    positivity

  have hp : 0 < h := by omega
  have dp : 0 < d := by omega
  have den : 0 < (cubicDen h d)^3 := by unfold cubicDen; positivity
  have clear : auxCubic h d (d^4-1) (cubicDen h d) =
      auxCubic h d c 1 * (cubicDen h d)^3 := by
    rw [eq]
    unfold auxCubic cubicDen
    ring
  rcases lt_or_gt_of_ne (cubic_ne h d c eq) with neg | pos
  · right
    have lo := cubic_lower h d hh hd
    rw [clear, ← mul_assoc, ← neg_mul] at lo
    have hn : -300000000000 < d * auxCubic h d c 1 :=
      lt_of_mul_lt_mul_right lo den.le
    have hm : d * auxCubic h d c 1 ≤ d * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) dp.le
    omega
  · left
    have hi := cubic_upper h d hh hd
    rw [clear, ← mul_assoc] at hi
    have hq : d^6 * auxCubic h d c 1 < 2307962*h^9 :=
      lt_of_mul_lt_mul_right hi den.le
    have h6 : d^6 < 2307962*h^9 :=
      lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) (by omega)) hq
    by_contra! hn
    have ht := pow_le_pow_left₀ (by positivity) hn 3
    nlinarith only [ht, h6, show 0 < h^9 by positivity]

/-!
The quartic is homogeneous of degree four in (c,z). Substituting
(d^4-1,L) for (c,z) thus clears exactly L^4 on a solution. Its
degree-sixteen part after substitution is divisible by h^13.
-/
set_option maxHeartbeats 16000000 in
theorem quartic_bound (h d c : ℤ) (hh : 1 ≤ h) (hd : 2 ≤ d)
    (eq : d^4-1 = 4*(3*d+h)^2*(2*d+h)*c) :
    d^9 < 183338133562*h^13 + 19000000000000000000*h*d^8 := by
  let auxQuartic (h d c z : ℤ) : ℤ :=
    (14383928290643569615*d^4 - 1625693972602475808*d^3*h
      + 175826929963377996*d^2*h^2 - 13985796865884408*d*h^3
      + 619881830492508*h^4)*z^4
    - (2079036603532767530808*d^3 + 844985790451409079468*d^2*h
      + 390843915313472856992*d*h^2 + 8205287277528184732*h^3)*c*z^3
    + (75682047375957244719168*d^2 + 69558104489557368528000*d*h
      + 16799455158786918380736*h^2)*c^2*z^2
    - (40127430500766887072256*d + 20990161662096975669504*h)*c^3*z
    - 1922002590162575425536*c^4

  let quarticDen (h d : ℤ) : ℤ := 4*(3*d+h)^2*(2*d+h)

  -- The only negative coefficient is the constant. Absorb it into h^4.
  have quartic_pos (h d : ℤ) (hh : 1 ≤ h) (hd : 2 ≤ d) :
      0 < auxQuartic h d (d^4-1) (quarticDen h d) := by
    have hp : 0 < h := by omega
    have dp : 0 < d := by omega
    have h4 : 0 ≤ h^4-1 := sub_nonneg.mpr (one_le_pow₀ hh)
    apply lt_of_le_of_lt (show 0 ≤ 1922002590162575425536*(h^4-1) by positivity)
    apply sub_pos.mp
    unfold auxQuartic quarticDen
    ring_nf
    positivity

  -- All negative terms in the difference have degrees 13 and 17.
  -- Their absolute values are d^9*A and d^9*B. Match them to positive
  -- terms of degree 21 using (d*h)^4 ≥ 1 and (d*h)^2 ≥ 1 respectively.
  have quartic_upper (h d : ℤ) (hh : 1 ≤ h) (hd : 2 ≤ d) :
      d^9 * auxQuartic h d (d^4-1) (quarticDen h d) <
        (183338133562*h^13 + 19000000000000000000*h*d^8)*(quarticDen h d)^4 := by
    have hp : 0 < h := by omega
    have dp : 0 < d := by omega
    have dh : 1 ≤ d*h := one_le_mul_of_one_le_of_one_le (by omega) hh
    have dh2 : 0 ≤ (d*h)^2-1 := sub_nonneg.mpr (one_le_pow₀ dh)
    have dh4 : 0 ≤ (d*h)^4-1 := sub_nonneg.mpr (one_le_pow₀ dh)
    let A := 83960646648387902678016*h^4 + 832194895190170769713152*d*h^3 +
      3047251355640686342550528*d^2*h^2 + 4881995801735400762273792*d^3*h +
      2896863006415866170904576*d^4
    let B := 268791282540590694091776*h^8 + 5413590192482369001916416*d*h^7 +
      47509663456644615832402944*d^2*h^6 + 237335506447634089873735680*d^3*h^5 +
      738063553303614396807235584*d^4*h^4 + 1462494901663010719503323136*d^5*h^3 +
      1802076853975080557977147392*d^6*h^2 + 1261393271328238028285386752*d^7*h +
      383656676593255733564006400*d^8
    apply sub_pos.mp
    apply lt_of_le_of_lt (show 0 ≤ d^9*(((d*h)^4-1)*A + ((d*h)^2-1)*B) by
      unfold A B
      positivity)
    apply sub_pos.mp
    unfold auxQuartic quarticDen A B
    ring_nf
    positivity

  have hp : 0 < h := by omega
  have dp : 0 < d := by omega
  have den : 0 < (quarticDen h d)^4 := by unfold quarticDen; positivity
  have clear : auxQuartic h d (d^4-1) (quarticDen h d) =
      auxQuartic h d c 1 * (quarticDen h d)^4 := by
    rw [show d^4-1 = quarticDen h d * c from eq]
    unfold auxQuartic
    ring
  have lo := quartic_pos h d hh hd
  rw [clear, ← zero_mul ((quarticDen h d)^4)] at lo
  have pos := lt_of_mul_lt_mul_right lo den.le
  have hi := quartic_upper h d hh hd
  rw [clear, ← mul_assoc] at hi
  exact lt_of_le_of_lt (le_mul_of_one_le_right (by positivity)
    (show 1 ≤ auxQuartic h d c 1 by omega)) (lt_of_mul_lt_mul_right hi den.le)

-- The small-d alternative in the cubic estimate still gives a uniform
-- bound after multiplying the cube of the quadratic estimate by d.
theorem uniform_square (h d : ℤ) (hh : 2048 < h) (hd : 2 ≤ d)
    (q : d^3 < 4440*h^5) (c : d^2 < 133*h^3 ∨ d < 300000000000) :
    d^2 < 31000*h^3 := by
  have hh0 : 0 < h := by omega
  have hd0 : 0 < d := by omega
  rcases c with small | bounded
  · linarith only [small, show 0 < h^3 by positivity]
  by_contra! hn
  have top := pow_le_pow_left₀ (show 0 ≤ d^3 by positivity) q.le 3
  have bot := pow_le_pow_left₀ (show 0 ≤ 31000*h^3 by positivity) hn 5
  have cmp := mul_le_mul bounded.le top (show 0 ≤ (d^3)^3 by positivity) (by norm_num)
  nlinarith only [bot, cmp, show 0 < h^15 by positivity]

-- The sharper cubic alternative absorbs the h*d^8 term. In the bounded
-- alternative d/h is small enough to use the uniform square estimate.
theorem uniform_ninth (h d : ℤ) (hh : 2048 < h) (hd : 2 ≤ d)
    (c : d^2 < 133*h^3 ∨ d < 300000000000)
    (u : d^2 < 31000*h^3)
    (q : d^9 < 183338133562*h^13 + 19000000000000000000*h*d^8) :
    d^9 < 1220^9*h^13 := by
  have hh0 : 0 < h := by omega
  have hd0 : 0 < d := by omega
  rcases c with small | bounded
  · have t := pow_le_pow_left₀ (sq_nonneg d) small.le 4
    have cmp := mul_le_mul_of_nonneg_left t hh0.le
    nlinarith only [q, cmp, show 0 < h^13 by positivity]
  · have t := pow_le_pow_left₀ (sq_nonneg d) u.le 4
    have lin : d ≤ 150000000*h := by omega
    have cmp := mul_le_mul lin t (show 0 ≤ (d^2)^4 by positivity) (by positivity)
    nlinarith only [cmp, show 0 < h^13 by positivity]

end TailBounds

/-- Recover the original divisibility from the cubic and the residue.
This direction is needed to narrow H2 itself, including arbitrary putative
roots, without assuming that the roots came from the original problem. -/
theorem divisor_of_root {h d e : ℤ} (hr : e % 432 = (7*h-6*d) % 432)
    (he : e * (2 * (3*d+h)^2 * (2*d+h)) = 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216) :
    4*(3*d+h)^2*(2*d+h) ∣ d^4-1 := by
  obtain ⟨c, rfl⟩ : ∃ c : ℤ, e = 7*h-6*d+432*c :=
    ⟨e / 432 - (7*h-6*d) / 432, by omega⟩
  refine ⟨c, ?_⟩
  have hmul : 216*(d^4-1) = 216*(4*(3*d+h)^2*(2*d+h)*c) := by
    linear_combination -he
  exact mul_left_cancel₀ (by decide : (216:ℤ) ≠ 0) hmul

/-- Square-modulus test from @flash631, desk note 1501217. -/
theorem square_filter {h d : ℤ} (hv : 4*(3*d+h)^2*(2*d+h) ∣ d^4-1) :
    (3*d+h)^2 ∣ h^4-81-4*(3*d+h)*h^3 := by
  obtain ⟨c, hc⟩ := hv
  refine ⟨324*(2*d+h)*c - (3*d+h)^2 + 4*(3*d+h)*h - 6*h^2, ?_⟩
  linear_combination 81*hc

/-- Necessary tests, including the explicit estimates before rounding.
The different bounds can be useful in different ranges of h. -/
theorem necessary_range {h d : ℤ} (hh : 2048 < h) (hd : 2 ≤ d)
    (hb : 2*d < 11*h^2) (hv : 4*(3*d+h)^2*(2*d+h) ∣ d^4-1) :
    (3*d+h)^2 ∣ h^4-81-4*(3*d+h)*h^3 ∧
    d^3 < 4440*h^5 ∧ (d^2 < 133*h^3 ∨ d < 300000000000) ∧
    d^2 < 31000*h^3 ∧
    d^9 < 183338133562*h^13 + 19000000000000000000*h*d^8 ∧
    d^9 < 1220^9*h^13 := by
  have sq := square_filter hv
  obtain ⟨c, hc⟩ := hv
  have q := TailBounds.quad_bound h d c hh hd hb hc
  have t := TailBounds.cubic_bound h d c (by omega) hd hc
  have u := TailBounds.uniform_square h d hh hd q t
  have v := TailBounds.quartic_bound h d c (by omega) hd hc
  exact ⟨sq, q, t, u, v, TailBounds.uniform_ninth h d hh hd t u v⟩

/-- Keep the original H2 interface. It suffices to search the narrower range. -/
theorem h2_iff_restricted : H2 ↔
    ∀ h d e : ℤ, 2048 < h → 2 ≤ d → 3*d+h ∣ h^4-81 → 2*d+h ∣ h^4-16 →
      1 ≤ e → e % 432 = (7*h-6*d) % 432 → 2*d*e < 11*h^2 →
      ((3*d+h)^2 ∣ h^4-81-4*(3*d+h)*h^3 ∧
       d^3 < 4440*h^5 ∧ (d^2 < 133*h^3 ∨ d < 300000000000) ∧
       d^2 < 31000*h^3 ∧
       d^9 < 183338133562*h^13 + 19000000000000000000*h*d^8 ∧
       d^9 < 1220^9*h^13) →
      e * (2 * (3*d+h)^2 * (2*d+h)) ≠ 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216 := by
  constructor
  · intro old h d e hh hd ha hb hp hr hs _
    exact old h d e hh hd ha hb hp hr hs
  · intro small h d e hh hd ha hb hp hr hs he
    have hbnd : 2*d < 11*h^2 := lt_of_le_of_lt
      (le_mul_of_one_le_right (by omega : 0 ≤ 2*d) hp) hs
    exact small h d e hh hd ha hb hp hr hs
      (necessary_range hh hd hbnd (divisor_of_root hr he)) he

/-- With the companion H1 proof, the restricted search is equivalent
to the unbounded parent step. -/
theorem parent_iff_restricted (cert : H1) : OMA.R_mo_181683_R2.H2 ↔
    ∀ h d e : ℤ, 2048 < h → 2 ≤ d → 3*d+h ∣ h^4-81 → 2*d+h ∣ h^4-16 →
      1 ≤ e → e % 432 = (7*h-6*d) % 432 → 2*d*e < 11*h^2 →
      ((3*d+h)^2 ∣ h^4-81-4*(3*d+h)*h^3 ∧
       d^3 < 4440*h^5 ∧ (d^2 < 133*h^3 ∨ d < 300000000000) ∧
       d^2 < 31000*h^3 ∧
       d^9 < 183338133562*h^13 + 19000000000000000000*h*d^8 ∧
       d^9 < 1220^9*h^13) →
      e * (2 * (3*d+h)^2 * (2*d+h)) ≠ 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216 := by
  constructor
  · intro parent h d e hh hd ha hb hp hr hs _ he
    have hbnd : 2*d < 11*h^2 := lt_of_le_of_lt
      (le_mul_of_one_le_right (by omega : 0 ≤ 2*d) hp) hs
    exact parent h d hh hd hbnd ha hb (divisor_of_root hr he)
  · exact fun small => main cert (h2_iff_restricted.mpr small)

end OMA.R_mo_181683_R2_H2_R1
