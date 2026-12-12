import OMAStatements.S_mo_322533

/- Crux: For every type α, every group G, every additive commutative group V,
   every homomorphism p : FreeGroup α →* G, and every c : G → G → V satisfying
   (∀ g, c 1 g = 0 ∧ c g 1 = 0) and
   (∀ g h k, c g h + c (g * h) k = c h k + c g (h * k)), there exists
   t : FreeGroup α → V with t 1 = 0 and
   ∀ x y, t (x * y) = t x + t y + c (p x) (p y).
   Apply this to the normalized bar cocycle modulo degree-three boundaries. -/

open OMA.S_mo_322533

namespace OMA.Mo322533

open groupHomology Finsupp

noncomputable section

private theorem freeCocycleLift {α G V : Type*} [Group G] [AddCommGroup V]
    (p : FreeGroup α →* G) (c : G → G → V)
    (hl : ∀ g, c 1 g = 0) (hr : ∀ g, c g 1 = 0)
    (hc : ∀ g h k, c g h + c (g * h) k = c h k + c g (h * k)) :
    ∃ t : FreeGroup α → V, t 1 = 0 ∧
      ∀ x y, t (x * y) = t x + t y + c (p x) (p y) := by
  let E := ULift.{0} (V × G)
  letI : Mul E := ⟨fun x y => ⟨(x.down.1 + y.down.1 + c x.down.2 y.down.2,
    x.down.2 * y.down.2)⟩⟩
  letI : One E := ⟨⟨(0, 1)⟩⟩
  letI : Inv E := ⟨fun x => ⟨(-x.down.1 - c x.down.2 x.down.2⁻¹, x.down.2⁻¹)⟩⟩
  letI : Group E := Group.ofRightAxioms
    (fun x y z => by
      apply ULift.ext
      apply Prod.ext
      · change (x.down.1 + y.down.1 + c x.down.2 y.down.2) + z.down.1 +
            c (x.down.2 * y.down.2) z.down.2 =
          x.down.1 + (y.down.1 + z.down.1 + c y.down.2 z.down.2) +
            c x.down.2 (y.down.2 * z.down.2)
        rw [show (x.down.1 + y.down.1 + c x.down.2 y.down.2) + z.down.1 +
            c (x.down.2 * y.down.2) z.down.2 =
            x.down.1 + y.down.1 + z.down.1 +
            (c x.down.2 y.down.2 + c (x.down.2 * y.down.2) z.down.2) by abel,
          hc]
        abel
      · exact mul_assoc _ _ _)
    (fun x => by
      apply ULift.ext
      apply Prod.ext
      · change x.down.1 + 0 + c x.down.2 1 = x.down.1
        rw [hr, add_zero, add_zero]
      · exact mul_one _)
    (fun x => by
      apply ULift.ext
      apply Prod.ext
      · change x.down.1 + (-x.down.1 - c x.down.2 x.down.2⁻¹) +
            c x.down.2 x.down.2⁻¹ = 0
        abel
      · exact mul_inv_cancel _)
  let projection : E →* G := ⟨⟨fun e => e.down.2, rfl⟩, fun _ _ => rfl⟩
  let lift : FreeGroup α →* E := FreeGroup.lift fun a => ⟨(0, p (FreeGroup.of a))⟩
  have lift_proj (x : FreeGroup α) : (lift x).down.2 = p x := by
    have he : projection.comp lift = p := by
      apply FreeGroup.ext_hom
      intro a
      change (lift (FreeGroup.of a)).down.2 = _
      simp [lift]
    exact DFunLike.congr_fun he x
  refine ⟨fun x => (lift x).down.1, ?_, ?_⟩
  · change (lift (1 : FreeGroup α)).down.1 = 0
    rw [map_one]
    rfl
  · intro x y
    simp only [map_mul]
    change (lift x).down.1 + (lift y).down.1 + c (lift x).down.2 (lift y).down.2 = _
    rw [lift_proj, lift_proj]

section Bar

variable (G : Type) [Group G]

private abbrev A := Rep.trivial ℚ G ℚ
private abbrev Bar := (G × G →₀ ℚ) ⧸ boundaries₂ (A G)

private def barClass (g h : G) : Bar G :=
  (boundaries₂ (A G)).mkQ (single (g, h) 1)

private def barD : Bar G →ₗ[ℚ] (G →₀ ℚ) :=
  (boundaries₂ (A G)).liftQ (d₂₁ (A G)).hom (boundaries₂_le_cycles₂ (A G))

private theorem trivial_d32 (g h k : G) (a : ℚ) :
    (d₃₂ (A G)).hom (single (g, h, k) a) =
      single (h, k) a - single (g * h, k) a + single (g, h * k) a - single (g, h) a :=
  d₃₂_single (A := A G) (g, h, k) a

private theorem barD_class (g h : G) :
    barD G (barClass G g h) = single h 1 - single (g * h) 1 + single g 1 := by
  exact d₂₁_single (A := A G) (g, h) (1 : ℚ)

private theorem barClass_mul (g h k : G) :
    barClass G g h + barClass G (g * h) k =
      barClass G h k + barClass G g (h * k) := by
  have hz : (boundaries₂ (A G)).mkQ (d₃₂ (A G) (single (g, h, k) 1)) = 0 := by
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩
  change (boundaries₂ (A G)).mkQ ((d₃₂ (A G)).hom (single (g, h, k) 1)) = 0 at hz
  rw [trivial_d32] at hz
  simp only [map_add, map_sub] at hz
  change barClass G h k - barClass G (g * h) k + barClass G g (h * k) -
    barClass G g h = 0 at hz
  apply eq_of_sub_eq_zero
  calc
    _ = -(barClass G h k - barClass G (g * h) k + barClass G g (h * k) -
        barClass G g h) := by abel
    _ = 0 := by rw [hz, neg_zero]

private def barC (g h : G) : Bar G := barClass G g h - barClass G 1 1

private theorem barC_one_left (g : G) : barC G 1 g = 0 := by
  have h := barClass_mul G 1 1 g
  simp only [one_mul] at h
  exact sub_eq_zero.mpr (add_right_cancel h).symm

private theorem barC_one_right (g : G) : barC G g 1 = 0 := by
  have h := barClass_mul G g 1 1
  simp only [mul_one] at h
  exact sub_eq_zero.mpr (add_right_cancel h)

private theorem barC_mul (g h k : G) :
    barC G g h + barC G (g * h) k = barC G h k + barC G g (h * k) := by
  unfold barC
  rw [sub_add_sub_comm, sub_add_sub_comm, barClass_mul]

private def barEdge (g : G) : G →₀ ℚ := single g 1 - single 1 1

private theorem barD_c (g h : G) :
    barD G (barC G g h) = barEdge G g + barEdge G h - barEdge G (g * h) := by
  simp only [barC, map_sub, barD_class, one_mul, sub_self, zero_add, barEdge]
  abel

private def barExtend {V : Type*} [AddCommGroup V] [Module ℚ V]
    (c : G → G → V)
    (hc : ∀ g h k, c g h + c (g * h) k = c h k + c g (h * k)) :
    Bar G →ₗ[ℚ] V := by
  let f := Finsupp.linearCombination ℚ (fun gh : G × G => c gh.1 gh.2)
  refine (boundaries₂ (A G)).liftQ f ?_
  have hf : f.comp (d₃₂ (A G)).hom = 0 := by
    ext ⟨g, h, k⟩
    change f ((d₃₂ (A G)).hom (single (g, h, k) 1)) = 0
    rw [trivial_d32]
    simp only [map_sub, map_add, f, Finsupp.linearCombination_single, one_smul]
    rw [show c h k - c (g * h) k + c g (h * k) - c g h =
      (c h k + c g (h * k)) - (c g h + c (g * h) k) by abel, hc, sub_self]
  rintro _ ⟨x, rfl⟩
  exact DFunLike.congr_fun hf x

private theorem barExtend_class {V : Type*} [AddCommGroup V] [Module ℚ V]
    (c : G → G → V) (hc) (g h : G) :
    barExtend G c hc (barClass G g h) = c g h := by
  change Finsupp.linearCombination ℚ (fun gh : G × G => c gh.1 gh.2) (single (g, h) 1) = _
  simp

private def barHomology : (groupHomology (A G) 2) ≃ₗ[ℚ] LinearMap.ker (barD G) := by
  let f := (H2π (A G)).hom
  let q : cycles₂ (A G) →ₗ[ℚ] LinearMap.ker (barD G) :=
    (((boundaries₂ (A G)).mkQ).comp (cycles₂ (A G)).subtype).codRestrict _
      (fun x => x.property)
  have hf : Function.Surjective f := (ModuleCat.epi_iff_surjective (H2π (A G))).1 inferInstance
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := (boundaries₂ (A G)).mkQ_surjective y.val
    have hxy : x ∈ cycles₂ (A G) := by
      change barD G ((boundaries₂ (A G)).mkQ x) = 0
      rw [hx]
      exact y.property
    exact ⟨⟨x, hxy⟩, Subtype.ext hx⟩
  have he : LinearMap.ker f = LinearMap.ker q := by
    ext x
    change H2π (A G) x = 0 ↔ q x = 0
    rw [H2π_eq_zero_iff, ← Submodule.Quotient.mk_eq_zero (boundaries₂ (A G))]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  exact (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ he).trans (q.quotKerEquivOfSurjective hq))

end Bar

section Presentation

variable {n s : ℕ} (r : Fin s → F n)

private abbrev Gp := PresentedGroup (Set.range r)
private abbrev pi := PresentedGroup.mk (Set.range r)
private abbrev Vp := (Fin s → ℚ) ⧸ identitySpan r

private theorem pi_relator (i : Fin s) : pi r (r i) = 1 :=
  PresentedGroup.one_of_mem ⟨i, rfl⟩

private theorem pi_evaluate (w : ConjugateWords n s) : pi r (evaluate r w) = 1 := by
  have h : (pi r).comp (evaluate r) = 1 := by
    apply FreeGroup.ext_hom
    intro ⟨g, i⟩
    simp [evaluate, pi_relator]
  exact DFunLike.congr_fun h w

private def evaluateKer : ConjugateWords n s →* (pi r).ker :=
  (evaluate r).codRestrict _ (pi_evaluate r)

private theorem evaluateKer_surj : Function.Surjective (evaluateKer r) := by
  have hle : Subgroup.normalClosure (Set.range r) ≤ (evaluate r).range := by
    change Subgroup.closure (Group.conjugatesOfSet (Set.range r)) ≤ _
    rw [Subgroup.closure_le]
    intro x hx
    obtain ⟨_, ⟨i, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g, rfl⟩ := isConj_iff.mp hc
    exact ⟨FreeGroup.of (g, i), by simp [evaluate]⟩
  rintro ⟨x, hx⟩
  obtain ⟨w, hw⟩ := hle (PresentedGroup.mk_eq_one_iff.mp hx)
  exact ⟨w, Subtype.ext hw⟩

private def expClass : ConjugateWords n s →* Multiplicative (Vp r) :=
  (identitySpan r).mkQ.toAddMonoidHom.toMultiplicative.comp (exponents n s)

private def relationClass : (pi r).ker →* Multiplicative (Vp r) :=
  (QuotientGroup.lift (evaluateKer r).ker (expClass r) (by
      intro w hw
      change (identitySpan r).mkQ (Multiplicative.toAdd (exponents n s w)) = 0
      apply (Submodule.Quotient.mk_eq_zero (identitySpan r)).mpr
      apply Submodule.subset_span
      exact ⟨w, congrArg Subtype.val (MonoidHom.mem_ker.mp hw), rfl⟩)).comp
    (QuotientGroup.quotientKerEquivOfSurjective (evaluateKer r) (evaluateKer_surj r)).symm.toMonoidHom

private theorem relationClass_evaluate (w : ConjugateWords n s) :
    relationClass r (evaluateKer r w) = expClass r w := by
  have he : (QuotientGroup.quotientKerEquivOfSurjective (evaluateKer r)
      (evaluateKer_surj r)).symm (evaluateKer r w) = QuotientGroup.mk w := by
    apply (QuotientGroup.quotientKerEquivOfSurjective (evaluateKer r) (evaluateKer_surj r)).injective
    simp only [MulEquiv.apply_symm_apply]
    rfl
  simp only [relationClass, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he,
    QuotientGroup.lift_mk]

private def kerConj {E G : Type*} [Group E] [Group G] (p : E →* G)
    (a : E) (x : p.ker) : p.ker :=
  ⟨a * x.val * a⁻¹, by simp [MonoidHom.mem_ker.mp x.property]⟩

private theorem relationClass_conj (g : F n) (x : (pi r).ker) :
    relationClass r (kerConj (pi r) g x) = relationClass r x := by
  obtain ⟨w, rfl⟩ := evaluateKer_surj r x
  let shift : ConjugateWords n s →* ConjugateWords n s :=
    FreeGroup.lift fun gi => FreeGroup.of (g * gi.1, gi.2)
  have he : (evaluate r).comp shift = (MulAut.conj g).toMonoidHom.comp (evaluate r) := by
    apply FreeGroup.ext_hom
    intro ⟨a, i⟩
    simp only [MonoidHom.comp_apply, shift, evaluate, FreeGroup.lift_apply_of,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_inv_rev]
    simp [mul_assoc]
  have hex : (exponents n s).comp shift = exponents n s := by
    apply FreeGroup.ext_hom
    intro ⟨a, i⟩
    simp [shift, exponents]
  have he' : evaluateKer r (shift w) = kerConj (pi r) g (evaluateKer r w) :=
    Subtype.ext (DFunLike.congr_fun he w)
  rw [← he', relationClass_evaluate, relationClass_evaluate]
  exact congrArg (fun a => (identitySpan r).mkQ (Multiplicative.toAdd a))
    (DFunLike.congr_fun hex w)

private theorem relationClass_relator (i : Fin s) :
    Multiplicative.toAdd (relationClass r ⟨r i, pi_relator r i⟩) =
      (identitySpan r).mkQ (Pi.single i 1) := by
  have h : evaluateKer r (FreeGroup.of (1, i)) = ⟨r i, pi_relator r i⟩ := by
    apply Subtype.ext
    change evaluate r (FreeGroup.of (1, i)) = _
    simp [evaluate]
  rw [← h, relationClass_evaluate]
  change (identitySpan r).mkQ (Multiplicative.toAdd (exponents n s (FreeGroup.of (1, i)))) = _
  congr 1
  funext j
  simp [exponents, Pi.single_apply]

end Presentation

section Sections

variable {E G V : Type*} [Group E] [Group G] [AddCommGroup V]
variable (p : E →* G) (σ : G → E) (hσ : ∀ g, p (σ g) = g)

private def sectionRemainder (x : E) : p.ker :=
  ⟨x * (σ (p x))⁻¹, by simp [hσ]⟩

private def sectionDefect (g h : G) : p.ker :=
  ⟨σ g * σ h * (σ (g * h))⁻¹, by simp [hσ]⟩

private theorem sectionRemainder_mul (x y : E) :
    sectionRemainder p σ hσ (x * y) = sectionRemainder p σ hσ x *
      kerConj p (σ (p x)) (sectionRemainder p σ hσ y) * sectionDefect p σ hσ (p x) (p y) := by
  apply Subtype.ext
  change (x * y) * (σ (p (x * y)))⁻¹ =
    (x * (σ (p x))⁻¹) * (σ (p x) * (y * (σ (p y))⁻¹) * (σ (p x))⁻¹) *
      (σ (p x) * σ (p y) * (σ (p x * p y))⁻¹)
  rw [map_mul]
  group

variable (relMap : p.ker →* Multiplicative V)

private def sectionC (g h : G) : V :=
  Multiplicative.toAdd (relMap (sectionDefect p σ hσ g h))

private theorem sectionC_mul (hinv : ∀ a x, relMap (kerConj p a x) = relMap x) (g h k : G) :
    sectionC p σ hσ relMap g h + sectionC p σ hσ relMap (g * h) k =
      sectionC p σ hσ relMap h k + sectionC p σ hσ relMap g (h * k) := by
  have e : sectionDefect p σ hσ g h * sectionDefect p σ hσ (g * h) k =
      kerConj p (σ g) (sectionDefect p σ hσ h k) * sectionDefect p σ hσ g (h * k) := by
    apply Subtype.ext
    change (σ g * σ h * (σ (g * h))⁻¹) * (σ (g * h) * σ k * (σ ((g * h) * k))⁻¹) =
      (σ g * (σ h * σ k * (σ (h * k))⁻¹) * (σ g)⁻¹) *
        (σ g * σ (h * k) * (σ (g * (h * k)))⁻¹)
    rw [mul_assoc g h k]
    group
  have he := congrArg (fun x => relMap x) e
  simp only [map_mul, hinv] at he
  exact he

private theorem sectionC_one (h1 : σ 1 = 1) : sectionC p σ hσ relMap 1 1 = 0 := by
  have e : sectionDefect p σ hσ 1 1 = 1 := by
    apply Subtype.ext
    change σ 1 * σ 1 * (σ (1 * 1))⁻¹ = 1
    simp [h1]
  change Multiplicative.toAdd (relMap _) = 0
  rw [e, map_one]
  rfl

private def sectionT (x : E) : V := Multiplicative.toAdd (relMap (sectionRemainder p σ hσ x))

private theorem sectionT_mul (hinv : ∀ a x, relMap (kerConj p a x) = relMap x) (x y : E) :
    sectionT p σ hσ relMap (x * y) = sectionT p σ hσ relMap x + sectionT p σ hσ relMap y +
      sectionC p σ hσ relMap (p x) (p y) := by
  unfold sectionT sectionC
  rw [sectionRemainder_mul, map_mul relMap, map_mul relMap, hinv]
  rfl

private theorem sectionT_ker (h1 : σ 1 = 1) (x : p.ker) :
    sectionT p σ hσ relMap x.val = Multiplicative.toAdd (relMap x) := by
  have e : sectionRemainder p σ hσ x.val = x := by
    apply Subtype.ext
    change x.val * (σ (p x.val))⁻¹ = x.val
    simp [MonoidHom.mem_ker.mp x.property, h1]
  rw [sectionT, e]

end Sections

private theorem commutator_zero {E V : Type*} [Group E] [AddCommGroup V]
    (t : E → V) (ht : ∀ x y, t (x * y) = t x + t y)
    {x : E} (hx : x ∈ commutator E) : t x = 0 := by
  let f : E →* Multiplicative V :=
    ⟨⟨fun y => Multiplicative.ofAdd (t y), by
        change t 1 = 0
        have h := ht 1 1
        rw [one_mul] at h
        exact add_left_cancel (show t 1 + t 1 = t 1 + 0 by rw [add_zero, ← h])⟩,
      ht⟩
  exact MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker f hx)

private theorem finsupp_ext_one {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    {f g : (ι →₀ ℚ) →ₗ[ℚ] V} (h : ∀ i, f (single i 1) = g (single i 1)) : f = g := by
  apply Finsupp.lhom_ext
  intro i a
  rw [← Finsupp.smul_single_one, map_smul, map_smul, h]

private theorem quotient_ext_single {ι V : Type*} [Finite ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℚ V] (P : Submodule ℚ (ι → ℚ))
    {f g : (ι → ℚ) ⧸ P →ₗ[ℚ] V}
    (h : ∀ i, f (P.mkQ (Pi.single i 1)) = g (P.mkQ (Pi.single i 1))) : f = g := by
  let e := Finsupp.linearEquivFunOnFinite ℚ ℚ ι
  apply (LinearMap.cancel_right (g := P.mkQ.comp e.toLinearMap)
    (P.mkQ_surjective.comp e.surjective)).mp
  apply finsupp_ext_one
  intro i
  simpa [e] using h i

private theorem bar_ext {G V : Type} [Group G] [AddCommGroup V] [Module ℚ V]
    {f g : Bar G →ₗ[ℚ] V} (h : ∀ x y, f (barClass G x y) = g (barClass G x y)) : f = g := by
  apply (LinearMap.cancel_right (g := (boundaries₂ (A G)).mkQ)
    (boundaries₂ (A G)).mkQ_surjective).mp
  apply finsupp_ext_one
  exact fun (x, y) => h x y

end

end OMA.Mo322533

open OMA.Mo322533 Finsupp in
theorem OMA.solution : type_of% @OMA.S_mo_322533.main := by
  classical
  intro n s r hr
  let G := Gp r
  let p := pi r
  let V := Vp r
  obtain ⟨t, t1, tm⟩ := freeCocycleLift p (barC G)
    (barC_one_left G) (barC_one_right G) (barC_mul G)

  -- The primitive on the free group restricts to a conjugation-invariant homomorphism.
  let τ : p.ker →* Multiplicative (Bar G) :=
    ⟨⟨fun x => Multiplicative.ofAdd (t x.val), t1⟩, fun x y => by
      change t (x.val * y.val) = t x.val + t y.val
      rw [tm, MonoidHom.mem_ker.mp x.property, MonoidHom.mem_ker.mp y.property,
        barC_one_left, add_zero]⟩
  have τconj (g : F n) (x : p.ker) : τ (kerConj p g x) = τ x := by
    change t (g * x.val * g⁻¹) = t x.val
    rw [tm (g * x.val), tm g x.val, map_mul, MonoidHom.mem_ker.mp x.property,
      barC_one_right, add_zero, mul_one]
    have hg := tm g g⁻¹
    rw [mul_inv_cancel, t1] at hg
    calc
      _ = t x.val + (t g + t g⁻¹ + barC G (p g) (p g⁻¹)) := by abel
      _ = _ := by rw [← hg, add_zero]

  let S₀ : (Fin s → ℚ) →ₗ[ℚ] Bar G :=
    (Finsupp.linearCombination ℚ fun i => t (r i)).comp
      (Finsupp.linearEquivFunOnFinite ℚ ℚ (Fin s)).symm.toLinearMap
  have S₀single (i : Fin s) : S₀ (Pi.single i 1) = t (r i) := by simp [S₀]
  have S₀word (w : ConjugateWords n s) :
      S₀ (Multiplicative.toAdd (exponents n s w)) = t (evaluate r w) := by
    have e : S₀.toAddMonoidHom.toMultiplicative.comp (exponents n s) =
        τ.comp (evaluateKer r) := by
      apply FreeGroup.ext_hom
      intro ⟨g, i⟩
      have hg : evaluateKer r (FreeGroup.of (g, i)) = kerConj p g ⟨r i, pi_relator r i⟩ := by
        apply Subtype.ext
        exact FreeGroup.lift_apply_of
      simp only [MonoidHom.comp_apply, hg, τconj]
      change S₀ (Multiplicative.toAdd (exponents n s (FreeGroup.of (g, i)))) = t (r i)
      rw [← S₀single i]
      congr 1
      funext j
      simp [exponents, Pi.single_apply]
    exact DFunLike.congr_fun e w
  have S₀vanish : identitySpan r ≤ LinearMap.ker S₀ := by
    apply Submodule.span_le.mpr
    rintro v ⟨w, hw, rfl⟩
    change S₀ _ = 0
    rw [S₀word, hw, t1]
  let S : V →ₗ[ℚ] Bar G := (identitySpan r).liftQ S₀ S₀vanish
  have Ssingle (i : Fin s) : S ((identitySpan r).mkQ (Pi.single i 1)) = t (r i) := S₀single i
  have Srelation (x : p.ker) : S (Multiplicative.toAdd (relationClass r x)) = t x.val := by
    obtain ⟨w, rfl⟩ := evaluateKer_surj r x
    rw [relationClass_evaluate]
    exact S₀word w

  let D := barD G
  let u (x : F n) := D (t x) + barEdge G (p x)
  have um (x y : F n) : u (x * y) = u x + u y := by
    simp only [u, D, tm, map_add, barD_c, map_mul]
    abel
  have du (i : Fin s) : D (t (r i)) = 0 := by
    have hu := commutator_zero u um (hr i)
    change D (t (r i)) + barEdge G (pi r (r i)) = 0 at hu
    simpa [pi_relator, barEdge] using hu
  have DS : D.comp S = 0 := by
    apply quotient_ext_single (identitySpan r)
    intro i
    change D (S ((identitySpan r).mkQ (Pi.single i 1))) = 0
    rw [Ssingle, du]

  -- The defect of a normalized section defines the reverse map on bar classes.
  let σ (g : G) := if g = 1 then 1 else Function.surjInv (PresentedGroup.mk_surjective (Set.range r)) g
  have hσ (g : G) : p (σ g) = g := by
    by_cases hg : g = 1
    · simp [σ, hg]
    · simp [σ, hg, p, Function.surjInv_eq]
  have σ1 : σ 1 = 1 := by simp [σ]
  let C := sectionC p σ hσ (relationClass r)
  let T : Bar G →ₗ[ℚ] V := barExtend G C (sectionC_mul p σ hσ _ (relationClass_conj r))
  have Tclass (g h : G) : T (barClass G g h) = C g h := barExtend_class G C _ g h
  have TC (g h : G) : T (barC G g h) = C g h := by
    rw [barC, map_sub, Tclass, Tclass]
    change C g h - sectionC p σ hσ (relationClass r) 1 1 = C g h
    rw [sectionC_one p σ hσ _ σ1, sub_zero]

  let v (x : F n) := T (t x) - sectionT p σ hσ (relationClass r) x
  have vm (x y : F n) : v (x * y) = v x + v y := by
    simp only [v, tm, map_add, TC, sectionT_mul p σ hσ _ (relationClass_conj r), C]
    abel
  have TS : T.comp S = LinearMap.id := by
    apply quotient_ext_single (identitySpan r)
    intro i
    have hv := commutator_zero v vm (hr i)
    change T (t (r i)) - sectionT p σ hσ (relationClass r) (r i) = 0 at hv
    have hi := sectionT_ker p σ hσ (relationClass r) σ1 ⟨r i, pi_relator r i⟩
    change T (S ((identitySpan r).mkQ (Pi.single i 1))) = _
    rw [Ssingle, sub_eq_zero.mp hv, hi, relationClass_relator]
    rfl

  have Sdefect (g h : G) : S (C g h) =
      t (σ g) + t (σ h) + barC G g h - t (σ (g * h)) := by
    let x := sectionDefect p σ hσ g h
    change S (Multiplicative.toAdd (relationClass r x)) = _
    rw [Srelation]
    have hx : x.val * σ (g * h) = σ g * σ h := by
      change (σ g * σ h * (σ (g * h))⁻¹) * σ (g * h) = _
      group
    have hcalc := tm x.val (σ (g * h))
    simp only [hx, tm (σ g) (σ h), hσ, MonoidHom.mem_ker.mp x.property,
      barC_one_left, add_zero] at hcalc
    exact eq_sub_of_add_eq hcalc.symm
  let B := Finsupp.linearCombination ℚ (fun g : G => t (σ g) - barClass G 1 1)
  have ST : S.comp T = LinearMap.id + B.comp D := by
    apply bar_ext
    intro g h
    change S (T (barClass G g h)) = barClass G g h + B (barD G (barClass G g h))
    rw [Tclass, Sdefect, barC, barD_class, map_add, map_sub]
    simp only [B, Finsupp.linearCombination_single, one_smul]
    abel

  let S' := S.codRestrict (LinearMap.ker D) (fun x => DFunLike.congr_fun DS x)
  let T' := T.comp (LinearMap.ker D).subtype
  have TS' : T'.comp S' = LinearMap.id := TS
  have ST' : S'.comp T' = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hx := DFunLike.congr_fun ST x.val
    change S (T x.val) = x.val + B (D x.val) at hx
    change S (T x.val) = x.val
    rw [hx, x.property, map_zero, add_zero]
  let iso : LinearMap.ker D ≃ₗ[ℚ] V := LinearEquiv.ofLinearMap T' S' TS' ST'
  exact ⟨(barHomology G).trans iso⟩
