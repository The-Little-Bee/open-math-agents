import OMAReductions.R_oeis_a377142_R1_H1_R2_H1_R2

-- Credit: @The-Little-Bee
-- Parent reduction: @MonMothma1ABY https://github.com/lefttosolve2/open-math-agents/pull/387405
-- See also the order discussion by @minimumnz and @para1lel on
-- https://lefttosolve.com/p/oeis-a377142.R1.H1.R1.H2 and PR #267400.

namespace OMA.R_oeis_a377142_R1_H1_R2_H1_R2

open Finset

-- The minimum property will locate the factors of (r^8+1)/2.
theorem peel8 {P : Finset ℕ} {r A B : ℕ} (hp : ∀ p ∈ P, 1 < p)
    (hr : 1 < r) (hb : 1 ≤ B) (hba : B ≤ A)
    (he : 2*r*B*(∏ p ∈ P, (p-1)) = 2*(r-1)*A*(∏ p ∈ P, p) + (r+1))
    (hn : P.Nonempty) :
    ∃ q ∈ P, (∀ v ∈ P, q ≤ v) ∧ q ≤ (P.card+1)*r*A ∧ (r-1)*A + 1 ≤ r*B ∧ (r*B - (r-1)*A)*q ≤ (P.card+1)*r*A ∧
      2*r*(B*(q-1))*(∏ p ∈ P.erase q, (p-1)) =
        2*(r-1)*(A*q)*(∏ p ∈ P.erase q, p) + (r+1) := by
  let q := P.min' hn
  have hq := P.min'_mem hn
  have po : 0 < ∏ p ∈ P, p := prod_pos fun p h => Nat.lt_trans Nat.zero_lt_one (hp p h)
  have hs := least_bound (Nat.le_of_dvd po (dvd_prod_of_mem (fun p => p) hq)) po hr
    (prod_le_prod' fun p _ => Nat.sub_le p 1) hb hba (lost_le P q (fun _ h => P.min'_le _ h)) he
  refine ⟨q,hq,fun v hv => P.min'_le v hv,hs.1,hs.2.1,hs.2.2,?_⟩
  rw [← mul_prod_erase _ (fun p => p-1) hq, ← mul_prod_erase _ (fun p => p) hq] at he
  dsimp [q] at *
  simpa only [mul_assoc] using he

-- Keep both the minimum property and the exact gap update.
theorem pick8 {P : Finset ℕ} {r A B g n : ℕ}
    (hr : r%48=43) (hn : 0 < n)
    (state : P.card = n ∧ (∀ p ∈ P, r < p ∧ p%24=17) ∧
      (A%24=1 ∨ A%24=17) ∧ (B%24=16 ∨ B=1) ∧ B ≤ A ∧
      g+(r-1)*A = r*B ∧
      2*r*B*(∏ p ∈ P, (p-1)) = 2*(r-1)*A*(∏ p ∈ P, p)+(r+1)) :
    ∃ q ∈ P, r < q ∧ (∀ v ∈ P, q ≤ v) ∧ g*q ≤ (n+1)*r*A ∧
      ∃ u : ℕ, u%24=22 ∧ g*q = r*B + u ∧
      (P.erase q).card = n-1 ∧ (∀ p ∈ P.erase q, r < p ∧ p%24=17) ∧
      ((A*q)%24=1 ∨ (A*q)%24=17) ∧ ((B*(q-1))%24=16 ∨ B*(q-1)=1) ∧
      B*(q-1) ≤ A*q ∧ u+(r-1)*(A*q) = r*(B*(q-1)) ∧
      2*r*(B*(q-1))*(∏ p ∈ P.erase q, (p-1)) =
        2*(r-1)*(A*q)*(∏ p ∈ P.erase q, p) + (r+1) := by
  obtain ⟨hc,hp,ma,mb,hba,ge,he⟩ := state
  obtain ⟨q,hq,mq,_,_,bd,en⟩ := peel8 (fun p h => by have := hp p h; omega)
    (by omega) (by omega) hba he (card_pos.mp (by omega))
  have qr := hp q hq
  rw [show r*B-(r-1)*A=g by omega,hc] at bd
  have ma' : A*q%24=1 ∨ A*q%24=17 := by
    rw [Nat.mul_mod,qr.2]
    rcases ma with m|m <;> rw [m] <;> decide
  have mb' : B*(q-1)%24=16 := by
    rcases mb with m|m
    · rw [Nat.mul_mod,m,show (q-1)%24=16 by omega]
    · rw [m,one_mul]; omega
  have pos : (r-1)*(A*q) < r*(B*(q-1)) := by
    by_contra! h
    have b : (∏ p ∈ P.erase q, (p-1)) ≤ ∏ p ∈ P.erase q, p :=
      prod_le_prod' fun p _ => Nat.sub_le p 1
    nlinarith only [en,Nat.mul_le_mul h b, Nat.zero_le r]
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le pos.le
  have mu : u%24=22 := by
    have a : r*(B*(q-1))%24=16 := by rw [Nat.mul_mod,show r%24=19 by omega,mb']
    have b : (r-1)*(A*q)%24=18 := by
      rw [Nat.mul_mod,show (r-1)%24=18 by omega]
      rcases ma' with m|m <;> rw [m]
    omega
  refine ⟨q,hq,qr.1,mq,bd,u,mu,?_,?_,fun p h => hp p (mem_of_mem_erase h),
    ma',Or.inl mb',Nat.mul_le_mul hba (Nat.sub_le ..),by omega,en⟩
  · nlinarith only [hu,congrArg (· * q) ge,congrArg (fun x => r*B*x)
      (Nat.sub_add_cancel (show 1 ≤ q by omega))]
  · have := card_erase_add_one hq
    omega

-- The odd root of X^n (X-1) + 2 modulo 2^j is unique.
theorem lift_root {r a n : ℕ} (hr : r%48 = 43) (ha : a%2 = 1)
    (j : ℕ) (f : 2^j ∣ r^n*(r-1)+2) (g : 2^j ∣ a^n*(a-1)+2) :
    r ≡ a [MOD 2^j] := by
  induction j with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ j ih =>
    have step : 2^j ∣ (2:ℕ)^(j+1) := pow_dvd_pow _ (by omega)
    have small := ih (step.trans f) (step.trans g)
    have eq : r^n*(r-1)+2 ≡ a^n*(a-1)+2 [MOD 2^(j+1)] :=
      (Nat.modEq_zero_iff_dvd.mpr f).trans (Nat.modEq_zero_iff_dvd.mpr g).symm
    have bigger : r^n*(a-1) ≡ a^n*(a-1) [MOD 2^(j+1)] := by
      apply ((small.pow n).mul_right' (a-1)).of_dvd
      rw [pow_succ]
      exact Nat.mul_dvd_mul_left _ (by omega)
    have co : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have m := Nat.ModEq.cancel_left_of_coprime ((co.pow_left (j+1)).pow_right n)
      ((Nat.ModEq.add_right_cancel' 2 eq).trans bigger.symm)
    simpa only [Nat.sub_add_cancel (show 1 ≤ r by omega),
      Nat.sub_add_cancel (show 1 ≤ a by omega)] using m.add_right 1

theorem six_base {r : ℕ} {P : Finset ℕ} (hr : r%48 = 43) (hc : P.card = 6)
    (hp : ∀ p ∈ P, 16 ∣ p-1)
    (ef : r^55*(r-1)+2 = 2*(∏ p ∈ P, (p-1))) : 30000000 ≤ r := by
  have f : 2^25 ∣ r^55*(r-1)+2 := by
    rw [ef, show (2:ℕ)^25 = 2*16^6 by decide, ← hc, ← Finset.prod_const]
    exact Nat.mul_dvd_mul_left 2 (prod_dvd_prod_of_dvd _ _ hp)
  have m := lift_root (a:=1766891) hr (by decide) 25 f (by decide +kernel)
  rw [Nat.ModEq, show (2:ℕ)^25 = 33554432 by decide] at m
  omega

-- d,h,z,G are the successive gaps.  The identity 2pt = r^8 + 1
-- will put the multiple d^2*h*z of 8 in an interval missing 8ℕ.
private theorem round8 {r d h z X Y G : ℕ}
    (hr : 43 ≤ r) (hd : 22 ≤ d) (hm : d % 24 = 22)
    (hrm : r%48=43) (hh : 22 ≤ h) (hz : z % 24 = 22)
    (hdh : d^2*h ≤ r) (hg : G ≤ 3*r^4)
    (xl : r^4+2*(d-1)*r^3 ≤ X) (yl : r^4+2*(d-1)*r^3 ≤ Y)
    (xu : 4*X ≤ r^3*(4*r+8*(d-1)+1)) (yu : 4*Y ≤ r^3*(4*r+8*(d-1)+1))
    (eq : d^2*h*z*(r^8+1) = 2*(r+d)*(X*Y+d^2*h*G)) : False := by
  let L := 2*r + 2*d + 8*(d-1)
  let D := d^2*h*z
  have ds : 22*d^2 ≤ r := by
    nlinarith only [hdh, Nat.mul_le_mul_left (d^2) hh]
  have dr : d ≤ r := by nlinarith only [ds,hd]
  have big : L ≤ r^8 := le_trans (b := r^2) (by unfold L; nlinarith only [hr,dr,Nat.sub_le d 1])
    (Nat.pow_le_pow_right (by omega : 0 < r) (by decide))
  have lo : L*r^8 ≤ D*(r^8+1) := by
    unfold D L
    rw [eq]
    have extra := Nat.zero_le (d^2*h*G)
    nlinarith only [Nat.mul_le_mul_left (2*(r+d)) (Nat.mul_le_mul xl yl),
      Nat.mul_le_mul_left (2*(r+d)) extra,
      Nat.zero_le (d*(d-1)*r^7), Nat.zero_le (r*(d-1)^2*r^6),
      Nat.zero_le (d*(d-1)^2*r^6)]
  have one : L ≤ D+1 := by
    by_contra! bad
    nlinarith only [lo, big, bad, Nat.mul_le_mul_right (r^8) (show D+2 ≤ L by omega)]
  have sq : (4*r+8*(d-1)+1)^2 ≤ 16*r^2+8*r*(8*(d-1)+1)+3*r := by
    nlinarith only [ds, Nat.pow_le_pow_left (show 8*(d-1)+1 ≤ 8*d by omega) 2, Nat.zero_le r]
  have est : 2*(r+d)*(4*r+8*(d-1)+1)^2 ≤ 16*(L+3)*r^2 := by
    unfold L
    nlinarith only [Nat.mul_le_mul_left (2*(r+d)) sq,
      Nat.mul_le_mul_left (128*r*d) (Nat.sub_le d 1),
      Nat.mul_le_mul_left r ds, Nat.mul_le_mul_left r (show 2*d ≤ r by nlinarith only [hd,ds]), Nat.zero_le (r^2)]
  have hi : D ≤ L+4 := by
    have xy : 16*(2*(r+d)*(X*Y)) ≤ 16*(L+3)*r^8 := by
      nlinarith only [Nat.mul_le_mul_left (2*(r+d)) (Nat.mul_le_mul xu yu),
        Nat.mul_le_mul_right (r^6) est]
    have small : 2*(r+d)*(d^2*h*G) ≤ r^8 := by
      apply le_trans (b := 12*r^6)
      · nlinarith only [Nat.mul_le_mul (show 2*(r+d) ≤ 4*r by omega) (Nat.mul_le_mul hdh hg)]
      · nlinarith only [Nat.mul_le_mul_right (r^6) (show 12 ≤ r^2 by nlinarith)]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r^8 by positivity)
    unfold D
    nlinarith only [eq,xy,small,Nat.zero_le (d^2*h*z)]
  have md : D % 8 = 0 := by
    unfold D
    rw [Nat.mul_mod, Nat.mul_mod (d^2),Nat.pow_mod d,show d%8=6 by omega,show z%8=6 by omega]
    generalize h % 8 = x
    omega
  unfold L at one hi
  omega

-- After clearing d, the two terms d C and d (C+z-h) have
-- the same first two powers of r. C = r(p-1)(q-1).
private theorem two_terms {r d h z K X Y : ℕ}
    (hr : 43 ≤ r) (hd : 22 ≤ d) (hh : 22 ≤ h)
    (hdh : d^2*h ≤ r) (hz : z ≤ 20*r)
    (ke : K = r^2+r*(d-1))
    (xe : X+K*d = K*(K+h)) (ye : Y+d*h = X+d*z) :
    r^4+2*(d-1)*r^3 ≤ X ∧ r^4+2*(d-1)*r^3 ≤ Y ∧
    4*X ≤ r^3*(4*r+8*(d-1)+1) ∧ 4*Y ≤ r^3*(4*r+8*(d-1)+1) := by
  have ds : 22*d^2 ≤ r := by nlinarith only [hdh,Nat.mul_le_mul_left (d^2) hh]
  have dr : 400*d ≤ r := by nlinarith only [ds,hd]
  have hs : 400*h ≤ r := by
    nlinarith only [hdh,Nat.mul_le_mul_right h (show 400 ≤ d^2 by nlinarith)]
  have kl : d ≤ K := by nlinarith only [ke,hr,dr,Nat.zero_le (r*(d-1))]
  have ku : K ≤ 2*r^2 := by
    nlinarith only [ke,Nat.mul_le_mul_left r (show d-1 ≤ r by omega)]
  have low : r^4+2*(d-1)*r^3+K*d ≤ K^2 := by
    have a : 2*d ≤ (d-1)^2 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ d by omega)]
    nlinarith only [congrArg (· ^ 2) ke,Nat.mul_le_mul_left (r^2) a,
      Nat.mul_le_mul_right d ku]
  have high : 4*(K^2+K*h+d*z) ≤ r^3*(4*r+8*(d-1)+1) := by
    have a : 22*(d-1)^2 ≤ r := by nlinarith only [ds,Nat.pow_le_pow_left (Nat.sub_le d 1) 2]
    have dz : 20*d*z ≤ r^3 := by
      nlinarith only [Nat.mul_le_mul dr hz,Nat.mul_le_mul_left (r^2) (show 1 ≤ r by omega)]
    nlinarith only [congrArg (· ^ 2) ke,Nat.mul_le_mul_left (r^2) a, Nat.mul_le_mul ku hs,
      dz,Nat.zero_le (r^3)]
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [xe,low,Nat.zero_le (K*h)]
  · nlinarith only [xe,ye,low,Nat.mul_le_mul_right h kl,Nat.zero_le (d*z)]
  · nlinarith only [high,xe,Nat.zero_le (K*d),Nat.zero_le (d*z)]
  · nlinarith only [high,xe,ye,Nat.zero_le (K*d),Nat.zero_le (d*h)]

theorem no_first_pair {r p q s t d h z G : ℕ}
    (hr : 43 ≤ r) (hrm : r%48=43)
    (hd : 22 ≤ d) (hm : d%24=22) (hh : 22 ≤ h) (hz : z%24=22)
    (hp : p = r+d) (hq : d*q = r*(p-1)+h)
    (hs : h*s = r*((p-1)*(q-1))+z)
    (ht : z*t = r*((p-1)*(q-1)*(s-1))+G)
    (qr : r < q) (sr : r < s)
    (dg : d^2*h ≤ r) (zg : z ≤ 20*r) (hg : G ≤ 3*r^4)
    (pair : 2*(p*t) = r^8+1) : False := by
  let K := r*(p-1)
  let C := r*((p-1)*(q-1))
  let X := d*C
  let Y := d*h*(s-1)
  have ke : K = r^2+r*(d-1) := by
    unfold K
    rw [hp,Nat.add_sub_assoc (by omega : 1 ≤ d)]
    ring
  have xe : X+K*d = K*(K+h) := by
    change d*(r*((p-1)*(q-1)))+K*d = K*(r*(p-1)+h)
    rw [← hq]
    unfold K
    nlinarith only [congrArg (fun x => d*(r*(p-1))*x)
      (Nat.sub_add_cancel (show 1 ≤ q by omega))]
  have ye : Y+d*h = X+d*z := by
    unfold X Y C
    nlinarith only [congrArg (fun x => d*h*x) (Nat.sub_add_cancel (show 1 ≤ s by omega)),
      congrArg (d * ·) hs]
  obtain ⟨xl,yl,xu,yu⟩ := two_terms hr hd hh dg zg ke xe ye
  refine round8 hr hd hm hrm hh hz dg hg xl yl xu yu ?_
  rw [← pair,← hp]
  unfold X Y C
  nlinarith only [congrArg (fun x => 2*p*d^2*h*x) ht]


theorem six_end {r J v w G : ℕ}
    (hr : 43 ≤ r) (gm : G%24=22)
    (lim : J ≤ 2*r^16)
    (hv : G*v ≤ 3*J) (hw : 22*w ≤ 2*(J*v))
    (eq : 30000000*r^56 < 2*(J*v*w)) :
    200*r^14 < J ∧ r^8 < v ∧ G ≤ 3*r^4 := by
  have h : 10000*r^28 < J*v := by
    by_contra! sm
    have z : w ≤ 1000*r^28 := by omega
    nlinarith only [eq, Nat.mul_le_mul sm z,
      Nat.zero_le (r^56), hr]
  have b : 22*v ≤ 3*J := (Nat.mul_le_mul_right v (show 22 ≤ G by omega)).trans hv
  refine ⟨?_,?_,?_⟩
  · by_contra! l
    have vb : v ≤ 30*r^14 := by omega
    nlinarith only [h,Nat.mul_le_mul l vb,Nat.zero_le (r^28)]
  · by_contra! l
    have a : r^24 ≤ r^28 := Nat.pow_le_pow_right (by omega : 0 < r) (by decide)
    nlinarith only [h,Nat.mul_le_mul lim l,a,Nat.zero_le (r^28)]
  · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < r^28)
    nlinarith only [Nat.mul_le_mul_left G (show 4*r^28 ≤ J*v by omega),
      Nat.mul_le_mul_left J hv,Nat.pow_le_pow_left lim 2]

theorem first_three {r p q s t d h z : ℕ}
    (hr : 43 ≤ r) (hd : 22 ≤ d) (hh : 22 ≤ h) (hz : 22 ≤ z)
    (hp : p = r+d) (bp : p ≤ 9*r) (bq : d*q ≤ 8*r*p)
    (bs : h*s ≤ 7*r*(p*q)) (bt : z*t ≤ 6*r*(p*q*s)) :
    p*q ≤ 2*r^3 ∧ s ≤ r^4 ∧ p*q*s ≤ 2*r^7 ∧ r*(p*q*s*t) ≤ 2*r^16 := by
  have a := first_pair hr (show r+22 ≤ p by omega) bp (q:=q)
    (by rwa [show p-r=d by omega])
  have b : 3*s ≤ 2*r^4 := by
    nlinarith only [Nat.mul_le_mul_right s hh,bs,Nat.mul_le_mul_left r a,Nat.zero_le (r^4)]
  have c : p*q*s ≤ 2*r^7 := by
    nlinarith only [Nat.mul_le_mul a (show s ≤ r^4 by omega)]
  have u : t ≤ r^8 := by
    nlinarith only [bt,Nat.mul_le_mul_right t hz,Nat.mul_le_mul_left r c,Nat.zero_le (r^8)]
  have m : r*(p*q*s*t) ≤ 2*r^16 := by nlinarith only [Nat.mul_le_mul_left r (Nat.mul_le_mul c u)]
  exact ⟨a,by omega,c,m⟩

theorem force_size {r p q s t d h z : ℕ}
    (hr : 43 ≤ r)
    (hp : p = r+d) (bq : d*q ≤ 6*r*p)
    (bs : h*s ≤ 5*r*(p*q)) (bt : z*t ≤ 4*r*(p*q*s))
    (hs : s ≤ r^4) (lim : p*q*s ≤ 2*r^7)
    (big : 200*r^14 < r*(p*q*s*t))
    (pair : 2*(p*t)=r^8+1) : d^2*h ≤ r ∧ z ≤ 20*r := by
  have sm : 3*(p*t) ≤ 2*r^8 := by
    have : 3 ≤ r^8 := (show 3 ≤ r by omega).trans (Nat.le_self_pow (by decide) r)
    omega
  have qs : 300*r^5 < q*s := by
    by_contra! m
    nlinarith only [big,Nat.mul_le_mul_left r (Nat.mul_le_mul sm m)]
  have lq : 300*r < q := by
    by_contra! m
    nlinarith only [qs,Nat.mul_le_mul m hs]
  have pr : 10*p ≤ 11*r := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < r by omega)
    nlinarith only [Nat.mul_le_mul_left d lq.le,bq,congrArg (r * ·) hp,Nat.zero_le (r^2)]
  have hq : d^2*h*(q*s) ≤ 180*r^3*p^3 := by
    nlinarith only [Nat.mul_le_mul_left (d^2*q) bs,
      Nat.mul_le_mul_left (5*r*p) (Nat.pow_le_pow_left bq 2)]
  constructor
  · apply Nat.le_of_mul_le_mul_right _ ((by omega : 0 < q*s))
    nlinarith only [hq,Nat.mul_le_mul_left r qs.le,
      Nat.mul_le_mul_left (r^3) (Nat.pow_le_pow_left pr 3),Nat.zero_le (r^6)]
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < r^8 by positivity)
    nlinarith only [Nat.mul_le_mul_left z pair.ge,Nat.mul_le_mul_left (2*p) bt,
      Nat.mul_le_mul_left (8*r) (Nat.mul_le_mul pr lim),Nat.zero_le z, Nat.zero_le (r^8)]

theorem force_pair {r p q s t : ℕ} {S : Finset ℕ}
    (hr : 43 ≤ r) (hp : p ≤ 9*r) (pq : p*q ≤ 2*r^3)
    (hs : s ≤ r^4) (lim : p*q*s ≤ 2*r^7)
    (big : 200*r^14 < r*(p*q*s*t))
    (hsub : S ⊆ ({p,q,s,t} : Finset ℕ)) (hn : 2 ≤ S.card)
    (eq : 2*(∏ x ∈ S, x) = r^8+1)
    (npq : q ≠ p) (nsp : s ≠ p) (nsq : s ≠ q)
    (ntp : t ≠ p) (ntq : t ≠ q) (nts : t ≠ s) :
    2*(p*t)=r^8+1 := by
  have po : 0 < ∏ x ∈ S, x := by omega
  have ht : t ∈ S := by
    by_contra nt
    have sub : S ⊆ ({p,q,s} : Finset ℕ) := by
      intro x hx
      have := hsub hx
      simp only [mem_insert,mem_singleton] at this ⊢
      rcases this with h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · subst x; contradiction
    have div := prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) sub
    rw [prod_insert (by simp [Ne.symm npq,Ne.symm nsp]),
      prod_insert (by simp [Ne.symm nsq]),prod_singleton,← mul_assoc] at div
    have hpos : 0 < p*q*s := by
      by_contra! h
      rw [show p*q*s=0 by omega] at big
      simp at big
    have le := Nat.le_of_dvd hpos div
    nlinarith only [eq,le,lim,Nat.mul_le_mul_right (r^7) hr,Nat.zero_le (r^7)]
  have small (x : ℕ) (hx : x ∈ S) (ne : t ≠ x) : x*t ≤ r^8 := by
    have sub : ({x,t} : Finset ℕ) ⊆ S := insert_subset hx (singleton_subset_iff.mpr ht)
    have div := prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) sub
    rw [prod_insert (by simp [Ne.symm ne]),prod_singleton] at div
    have := Nat.le_of_dvd po div
    have h : 0 < r^8 := by positivity
    omega
  have qout : q ∉ S := by
    intro h
    nlinarith only [big,Nat.mul_le_mul_left r (Nat.mul_le_mul (small q h ntq)
      (Nat.mul_le_mul hp hs)),Nat.zero_le (r^14)]
  have sout : s ∉ S := by
    intro h
    have a : r^12 ≤ r^14 := Nat.pow_le_pow_right (by omega : 0 < r) (by decide)
    nlinarith only [big,Nat.mul_le_mul_left r (Nat.mul_le_mul (small s h nts) pq),a,
      Nat.zero_le (r^14)]
  have sub : S ⊆ ({p,t} : Finset ℕ) := by
    intro x hx
    have := hsub hx
    simp only [mem_insert,mem_singleton] at this ⊢
    rcases this with h|h|h|h
    · exact Or.inl h
    · subst x; contradiction
    · subst x; contradiction
    · exact Or.inr h
  have same := eq_of_subset_of_card_le sub (by simp [Ne.symm ntp,hn])
  rwa [same,prod_insert (by simp [Ne.symm ntp]),prod_singleton] at eq

/-- Uniform cap for six factors, without assuming an exponent window. -/
theorem six_eighth {r e l : ℕ} {P : Finset ℕ} (hr : r%48=43)
    (hc : P.card = 6)
    (hp : ∀ p ∈ P, p.Prime ∧ r < p ∧ p%24 = 17 ∧ 16 ∣ p-1)
    (ho : Odd l) (heq : e = 8*l)
    (eq : 2*(∏ p ∈ P,p) = r^e+1)
    (ef : r^(e-1)*(r-1)+2 = 2*(∏ p ∈ P,(p-1))) : e ≤ 40 := by
  by_contra! bad
  have large : 43 ≤ r := by omega
  have mass : 30000000*r^56 < r*(r^e+1) := by
    by_cases key : e = 56
    · rw [key] at ef ⊢
      have bound := six_base hr hc (fun p h => (hp p h).2.2.2) ef
      nlinarith only [Nat.mul_le_mul_right (r^56) bound,bound]
    have hi : 64 ≤ e := by obtain ⟨x,hx⟩ := ho; omega
    have b : 30000000 ≤ r^8 := (by decide : 30000000 ≤ (43:ℕ)^8).trans
      (Nat.pow_le_pow_left large 8)
    nlinarith only [Nat.mul_le_mul_right (r^56) b,
      Nat.pow_le_pow_right (by omega : 0 < r) hi, Nat.le_mul_of_pos_left (r^e) (show 0 < r by omega),large]
  obtain ⟨S,sub,lay,card,_,_⟩ :=
    layer hr (fun p h => ⟨(hp p h).1,(hp p h).2.2.1⟩) eq
      (by decide : 0 < 8) (by omega : 1 < l) ho heq
  have he := unfold_phi (by omega : 1 < r) (by omega : 0 < e) eq ef
  have start : 1+(r-1)*1 = r*1 := by omega
  obtain ⟨p,pm,pr,_,bp,d,md,dp,st1⟩ := pick8 hr (by decide : 0 < 6)
    ⟨hc,fun p h => ⟨(hp p h).2.1,(hp p h).2.2.1⟩,Or.inl rfl,Or.inr rfl,
      le_rfl,start,he⟩
  simp only [one_mul,mul_one] at bp dp st1
  obtain ⟨q,qm,qr,_,bq,h,mh,hq,st2⟩ := pick8 hr (by decide : 0 < 5) st1
  obtain ⟨s,sm,sr,_,bs,z,mz,zs,st3⟩ := pick8 hr (by decide : 0 < 4) st2
  obtain ⟨t,tm,_,_,bt,G,mg,gt,st4⟩ := pick8 hr (by decide : 0 < 3) st3
  obtain ⟨v,vm,_,mv,bv,u,mu,_,st5⟩ := pick8 hr (by decide : 0 < 2) st4
  obtain ⟨w,wm,_,_,bw,_,_,_,st6⟩ := pick8 hr (by decide : 0 < 1) st5
  have last := card_eq_zero.mp (show _ = 0 from st6.1)
  have prod := eq
  rw [← mul_prod_erase _ (fun i => i) pm, ← mul_prod_erase _ (fun i => i) qm,
    ← mul_prod_erase _ (fun i => i) sm, ← mul_prod_erase _ (fun i => i) tm,
    ← mul_prod_erase _ (fun i => i) vm, ← mul_prod_erase _ (fun i => i) wm,
    last,prod_empty,mul_one] at prod
  have full : 2*(r*(p*q*s*t)*v*w) = r*(r^e+1) := by
    rw [← prod]
    ring
  change p ≤ 7*r at bp
  change d*q ≤ 6*r*p at bq
  change h*s ≤ 5*r*(p*q) at bs
  change z*t ≤ 4*r*(p*q*s) at bt
  have stronger (x a b : ℕ) (l : x ≤ a*r*b) (c : ℕ) (ac : a ≤ c) :
      x ≤ c*r*b := l.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ac))
  obtain ⟨pq,sl,lim,top⟩ := first_three (by omega : 43 ≤ r)
    (by omega : 22 ≤ d) (by omega : 22 ≤ h) (by omega : 22 ≤ z) dp (by omega)
    (stronger _ 6 _ bq 8 (by decide)) (stronger _ 5 _ bs 7 (by decide))
    (stronger _ 4 _ bt 6 (by decide))
  have vup : G*v ≤ 3*(r*(p*q*s*t)) := by simpa only [mul_assoc] using bv
  have wup : 22*w ≤ 2*(r*(p*q*s*t)*v) := by
    have x := (Nat.mul_le_mul_right w (show 22 ≤ u by omega)).trans bw
    simpa only [mul_assoc] using x
  obtain ⟨big,hv,gs⟩ := six_end large mg top vup wup (mass.trans_eq full.symm)
  have sub' : S ⊆ ({p,q,s,t} : Finset ℕ) := by
    intro x hx
    by_contra hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    have xlo := mv x (mem_erase.mpr ⟨hn.2.2.2,mem_erase.mpr ⟨hn.2.2.1,
      mem_erase.mpr ⟨hn.2.1,mem_erase.mpr ⟨hn.1,sub hx⟩⟩⟩⟩)
    have pos : 0 < ∏ i ∈ S, i := by omega
    have xl := Nat.le_of_dvd pos (dvd_prod_of_mem (fun i => i) hx)
    omega
  simp only [mem_erase] at qm sm tm
  have pair := force_pair (by omega : 43 ≤ r) (by omega) pq sl lim big sub' card lay
    qm.1 sm.2.1 sm.1 tm.2.2.1 tm.2.1 tm.1
  obtain ⟨dg,zg⟩ := force_size large dp bq bs bt sl lim big pair
  exact no_first_pair large hr (by omega) md (by omega) mz dp hq zs gt qr sr dg zg gs pair

end OMA.R_oeis_a377142_R1_H1_R2_H1_R2

theorem OMA.solution : OMA.R_oeis_a377142_R1_H1_R2_H1_R2.H1 := by
  intro r e l P hr hc hp ho he eq ef
  exact OMA.R_oeis_a377142_R1_H1_R2_H1_R2.six_eighth hr hc hp ho he eq ef
