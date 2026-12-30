module

public import Witness.QuadKleinIso
public import Witness.QuadExact
public import Witness.QuadIndex
public import Witness.ProjectiveFieldThreeSimple

set_option backward.privateInPublic true

@[expose] public section

set_option maxHeartbeats 1600000

open Matrix
open scoped MatrixGroups BigOperators commutatorElement

namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K : Type} [Field K]

/-! Scalar matrices act by the square of the scalar on bivectors. -/

lemma kleinLin_scalar (lam : K) :
    kleinLin (K:=K) (Matrix.scalar (Fin 4) lam) = (lam * lam) • LinearMap.id := by
  have hmat : Matrix.scalar (Fin 4) lam = Matrix.diagonal (fun _ : Fin 4 => lam) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [hmat]
  apply (kleinBasis (K:=K)).ext
  intro t
  rw [kleinLin_diag_basis]
  simp

/-! Perfectness of SL(4,K). -/

private theorem commutator_elementary_four (i j k : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (r : K) :
    ⁅HS.AlmostSimple.FieldRankOne.elementary i k hik (1:K),
      HS.AlmostSimple.FieldRankOne.elementary k j hkj r⁆ =
    HS.AlmostSimple.FieldRankOne.elementary i j hij r := by
  let a := HS.AlmostSimple.FieldRankOne.elementary i k hik (1:K)
  let b := HS.AlmostSimple.FieldRankOne.elementary k j hkj r
  let c := HS.AlmostSimple.FieldRankOne.elementary i j hij r
  let X : Matrix (Fin 4) (Fin 4) K := Matrix.single i k 1
  let Y : Matrix (Fin 4) (Fin 4) K := Matrix.single k j r
  let Z : Matrix (Fin 4) (Fin 4) K := Matrix.single i j r
  have hXY : X*Y=Z := by simp [X,Y,Z,Matrix.single_mul_single_same]
  have hYX : Y*X=0 := by dsimp [Y,X]; rw [Matrix.single_mul_single_of_ne (h := hij.symm)]
  have hZY : Z*Y=0 := by dsimp [Z,Y]; rw [Matrix.single_mul_single_of_ne (h := hkj.symm)]
  have hZX : Z*X=0 := by dsimp [Z,X]; rw [Matrix.single_mul_single_of_ne (h := hij.symm)]
  have hP : a*b=c*(b*a) := by
    apply Subtype.ext
    change a.val*b.val=c.val*(b.val*a.val)
    change (HS.AlmostSimple.FieldRankOne.elementary i k hik (1:K)).val *
        (HS.AlmostSimple.FieldRankOne.elementary k j hkj r).val =
      (HS.AlmostSimple.FieldRankOne.elementary i j hij r).val *
        ((HS.AlmostSimple.FieldRankOne.elementary k j hkj r).val *
          (HS.AlmostSimple.FieldRankOne.elementary i k hik (1:K)).val)
    rw [show (HS.AlmostSimple.FieldRankOne.elementary i k hik (1:K)).val = 1+X from
        HS.AlmostSimple.FieldRankOne.element_basis i k hik 1,
      show (HS.AlmostSimple.FieldRankOne.elementary k j hkj r).val = 1+Y from
        HS.AlmostSimple.FieldRankOne.element_basis k j hkj r,
      show (HS.AlmostSimple.FieldRankOne.elementary i j hij r).val = 1+Z from
        HS.AlmostSimple.FieldRankOne.element_basis i j hij r]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,hXY,hYX,hZY,hZX,add_zero]
    abel
  change ⁅a,b⁆ = c
  calc
    _ = a*b*(b*a)⁻¹ := by rw [commutatorElement_def, _root_.mul_inv_rev, mul_assoc]
    _ = c := by rw [hP, mul_inv_cancel_right]

theorem specialLinear_four_perfect :
    commutator (SL(4,K)) = ⊤ := by
  apply HS.AlmostSimple.FieldRankOne.eq_top_of_elementary
  intro i j hij a
  obtain ⟨k,hik,hkj⟩ := HS.AlmostSimple.FieldRankOne.field_third (n:=4) (by decide) i j
  rw [← commutator_elementary_four i j k hij hik hkj a]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-! The special linear group maps into the commutator of the orth group. -/

noncomputable def kleinSLComm :
    SL(4,K) →* commutator (orth (kleinQ (K:=K))) where
  toFun g := ⟨kleinSLHom (K:=K) g, by
    have hmem : g ∈ commutator (SL(4,K)) := by
      rw [specialLinear_four_perfect]; trivial
    have hm : (commutator (SL(4,K))).map (kleinSLHom (K:=K)) ≤
        commutator (orth (kleinQ (K:=K))) := by
      rw [map_commutator_eq]
      exact Subgroup.commutator_mono le_top le_top
    exact hm ⟨g, hmem, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ _ _)

lemma kleinSLComm_val_scalar (z : SL(4,K)) (hz : z ∈ Subgroup.center (SL(4,K))) :
    ∃ a : K, ∀ w : KleinW (K:=K),
      (((kleinSLComm (K:=K) z).val : orth (kleinQ (K:=K))).val) w = a • w := by
  obtain ⟨r, hr, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hz
  refine ⟨r*r, ?_⟩
  intro w
  change (kleinExt (K:=K) (SpecialLinearGroup.toLin' z) : KleinW (K:=K) ≃ₗ[K] KleinW (K:=K)) w =
    (r*r) • w
  have h1 : ((SpecialLinearGroup.toLin' z : KleinSpace (K:=K) ≃ₗ[K] KleinSpace (K:=K)) :
      KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K)) = Matrix.toLin' z.val := by
    exact SpecialLinearGroup.toLin'_to_linearMap z
  change (exteriorPower.map 2 ((SpecialLinearGroup.toLin' z :
      KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K))) w : KleinW (K:=K)) = (r*r) • w
  rw [h1]
  have hzval : z.val = Matrix.scalar (Fin 4) r := he.symm
  rw [hzval]
  have hs := kleinLin_scalar (K:=K) r
  have hfun := congrArg (fun f : KleinW (K:=K) →ₗ[K] KleinW (K:=K) => f w) hs
  simpa [kleinLin, LinearMap.smul_apply] using hfun

lemma kleinSLComm_center (z : SL(4,K)) (hz : z ∈ Subgroup.center (SL(4,K))) :
    kleinSLComm (K:=K) z ∈ Subgroup.center (commutator (orth (kleinQ (K:=K)))) := by
  obtain ⟨a, ha⟩ := kleinSLComm_val_scalar (K:=K) z hz
  rw [Subgroup.mem_center_iff]
  intro x
  apply Subtype.ext
  apply Subtype.ext
  apply LinearEquiv.ext
  intro w
  change (((x * kleinSLComm (K:=K) z : commutator (orth (kleinQ (K:=K)))).val : orth (kleinQ (K:=K))).val) w =
    (((kleinSLComm (K:=K) z * x : commutator (orth (kleinQ (K:=K)))).val : orth (kleinQ (K:=K))).val) w
  have hx : (((x * kleinSLComm (K:=K) z : commutator (orth (kleinQ (K:=K)))).val : orth (kleinQ (K:=K))).val) =
      ((x.val : orth (kleinQ (K:=K))).val) * (((kleinSLComm (K:=K) z).val : orth (kleinQ (K:=K))).val) := rfl
  have hz : (((kleinSLComm (K:=K) z * x : commutator (orth (kleinQ (K:=K)))).val : orth (kleinQ (K:=K))).val) =
      (((kleinSLComm (K:=K) z).val : orth (kleinQ (K:=K))).val) * ((x.val : orth (kleinQ (K:=K))).val) := rfl
  rw [hx, hz, LinearEquiv.mul_apply, LinearEquiv.mul_apply, ha w, map_smul]
  rw [ha (((x.val : orth (kleinQ (K:=K))).val) w)]

noncomputable def kleinProjHom :
    SL(4,K) →* project (orth (kleinQ (K:=K))) :=
  (centralProjection (commutator (orth (kleinQ (K:=K))))).comp
    (kleinSLComm (K:=K))

lemma kleinProjHom_center_le : Subgroup.center (SL(4,K)) ≤ (kleinProjHom (K:=K)).ker := by
  intro z hz
  rw [MonoidHom.mem_ker]
  change QuotientGroup.mk' (Subgroup.center (commutator (orth (kleinQ (K:=K)))))
    (kleinSLComm (K:=K) z) = 1
  exact (QuotientGroup.eq_one_iff (kleinSLComm (K:=K) z)).mpr (kleinSLComm_center (K:=K) z hz)

noncomputable def kleinPSLToProject :
    PSL(4,K) →* project (orth (kleinQ (K:=K))) :=
  QuotientGroup.lift (Subgroup.center (SL(4,K))) (kleinProjHom (K:=K))
    (kleinProjHom_center_le (K:=K))


/-! Transporting the Klein form to the split hyperbolic space. -/

noncomputable def kleinSpaceEquiv {E : Type} [AddCommGroup E] [Module K E] [Finite E]
    (hs : Module.finrank K E = 0) :
    KleinW (K:=K) ≃ₗ[K] Space K E 3 := by
  haveI : Module.Finite K E := Module.Finite.of_finite
  haveI : Subsingleton E := (Module.finrank_zero_iff (R:=K) (M:=E)).mp hs
  let eSpace : ((Fin 3 → K) × (Fin 3 → K)) ≃ₗ[K] Space K E 3 :=
  { toFun := fun p => (p.1, p.2, 0)
    invFun := fun x => (x.1, x.2.1)
    map_add' := by intro p q; simp
    map_smul' := by intro a p; simp
    left_inv := by intro p; rfl
    right_inv := by intro x; exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)) }
  exact (kleinPsi (K:=K)).trans eSpace

lemma form_kleinSpaceEquiv {E : Type} [AddCommGroup E] [Module K E] [Finite E]
    (Q : QuadraticForm K E) (hs : Module.finrank K E = 0) (x : KleinW (K:=K)) :
    form Q 3 (kleinSpaceEquiv (K:=K) hs x) = kleinQ (K:=K) x := by
  haveI : Module.Finite K E := Module.Finite.of_finite
  haveI : Subsingleton E := (Module.finrank_zero_iff (R:=K) (M:=E)).mp hs
  rw [form_apply]
  change (kleinPsi (K:=K) x).1 ⬝ᵥ (kleinPsi (K:=K) x).2 + Q 0 = kleinQ (K:=K) x
  rw [show Q 0 = 0 from map_zero Q, add_zero]
  rfl

noncomputable def orthCongr {A B : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (e : A ≃ₗ[K] B)
    (Q : QuadraticForm K A) (Q' : QuadraticForm K B)
    (h : ∀ x : A, Q' (e x) = Q x) : orth Q ≃* orth Q' where
  toFun g := ⟨e.symm.trans (g.val.trans e), by
    intro y
    change Q' (e (g.val (e.symm y))) = Q' y
    rw [h (g.val (e.symm y)), g.property, ← h (e.symm y), e.apply_symm_apply]⟩
  invFun g := ⟨e.trans (g.val.trans e.symm), by
    intro y
    change Q (e.symm (g.val (e y))) = Q y
    rw [← h (e.symm (g.val (e y))), e.apply_symm_apply, g.property, h y]⟩
  left_inv g := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro y
    change e.symm (e (g.val (e.symm (e y)))) = g.val y
    simp
  right_inv g := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro y
    change e (e.symm (g.val (e (e.symm y)))) = g.val y
    simp
  map_mul' g h' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro y
    change e ((g.val * h'.val) (e.symm y)) =
      e (g.val (e.symm (e (h'.val (e.symm y)))))
    rw [LinearEquiv.mul_apply, e.symm_apply_apply]

noncomputable def commutatorCongr {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    commutator A ≃* commutator B where
  toFun x := ⟨e x.val, by
    have hm : (commutator A).map e.toMonoidHom ≤ commutator B := by
      rw [map_commutator_eq]
      exact Subgroup.commutator_mono le_top le_top
    exact hm ⟨x.val, x.property, rfl⟩⟩
  invFun x := ⟨e.symm x.val, by
    have hm : (commutator B).map e.symm.toMonoidHom ≤ commutator A := by
      rw [map_commutator_eq]
      exact Subgroup.commutator_mono le_top le_top
    exact hm ⟨x.val, x.property, rfl⟩⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (map_mul e x.val y.val)

noncomputable def projectCongr {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    project A ≃* project B := by
  apply QuotientGroup.congr (Subgroup.center (commutator A))
    (Subgroup.center (commutator B)) (commutatorCongr e)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (Subgroup.centerCongr (commutatorCongr e) ⟨y, hy⟩).property
  · intro hx
    refine ⟨(commutatorCongr e).symm x, ?_, ?_⟩
    · exact (Subgroup.centerCongr (commutatorCongr e).symm ⟨x, hx⟩).property
    · exact (commutatorCongr e).apply_symm_apply x

noncomputable def kleinOrthEquiv {E : Type} [AddCommGroup E] [Module K E] [Finite E]
    (Q : QuadraticForm K E) (hs : Module.finrank K E = 0) :
    orth (kleinQ (K:=K)) ≃* orth (form Q 3) :=
  orthCongr (kleinSpaceEquiv (K:=K) hs) (kleinQ (K:=K)) (form Q 3)
    (fun x => form_kleinSpaceEquiv Q hs x)

noncomputable def kleinPSLHom {E : Type} [AddCommGroup E] [Module K E] [Finite E]
    (Q : QuadraticForm K E) (hs : Module.finrank K E = 0) :
    PSL(4,K) →* POmega Q 3 :=
  (projectCongr (kleinOrthEquiv Q hs)).toMonoidHom.comp (kleinPSLToProject (K:=K))


/-! A transvection acts nontrivially on bivectors. -/

private lemma toLin_elem02 (x : Fin 4 → K) :
    Matrix.toLin' (HS.AlmostSimple.FieldRankOne.elementary (K:=K) (n:=4) 0 2 (by decide) (1:K)).val x =
      x + (x 2) • kleinburgh (K:=K) 0 := by
  rw [Matrix.toLin'_apply]
  unfold HS.AlmostSimple.FieldRankOne.elementary
  rw [HS.AlmostSimple.FieldRankOne.mulVec_element]
  simp [HS.AlmostSimple.FieldRankOne.V, kleinburgh, Pi.basisFun_apply]

lemma kleinLin_elementary_02_iota_ne :
    kleinLin (K:=K) (HS.AlmostSimple.FieldRankOne.elementary (K:=K) (n:=4) 0 2 (by decide) (1:K)).val
      (exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![kleinburgh (K:=K) 1, kleinburgh (K:=K) 2] i))
    ≠ exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![kleinburgh (K:=K) 1, kleinburgh (K:=K) 2] i) := by
  intro h
  rw [kleinLin_iota2] at h
  have hfun : (fun i : Fin 2 => Matrix.toLin'
      (HS.AlmostSimple.FieldRankOne.elementary (K:=K) (n:=4) 0 2 (by decide) (1:K)).val
      ((fun i : Fin 2 => ![kleinburgh (K:=K) 1, kleinburgh (K:=K) 2] i) i)) =
      (fun i : Fin 2 => ![kleinburgh (K:=K) 1,
        kleinburgh (K:=K) 2 + kleinburgh (K:=K) 0] i) := by
    funext i; fin_cases i
    · simp only [Matrix.cons_val_zero]
      rw [toLin_elem02]
      simp [kleinburgh, Pi.basisFun_apply]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [toLin_elem02]
      simp [kleinburgh, Pi.basisFun_apply]
  rw [hfun] at h
  have hadd : exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![kleinburgh (K:=K) 1,
      kleinburgh (K:=K) 2 + kleinburgh (K:=K) 0] i) =
      exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![kleinburgh (K:=K) 1, kleinburgh (K:=K) 2] i) +
      exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![kleinburgh (K:=K) 1, kleinburgh (K:=K) 0] i) := by
    exact iota2_add_right _ _ _
  rw [hadd] at h
  have hc := congrArg ((kleinBasis (K:=K)).coord (Sum.inl 0)) h
  simp only [map_add, kleinBasis_coord_iota2] at hc
  simp [Matrix.det_fin_two, kPair, kleinburgh, Pi.basisFun_apply] at hc

lemma kleinPSLToProject_project (g : SL(4,K)) :
    kleinPSLToProject (K:=K) (HS.AlmostSimple.FieldRankOne.project 4 g) =
      kleinProjHom (K:=K) g := rfl

lemma kleinProjHom_ne_one :
    ∃ g : SL(4,K), kleinProjHom (K:=K) g ≠ 1 := by
  let g : SL(4,K) := HS.AlmostSimple.FieldRankOne.elementary (K:=K) (n:=4) 0 1 (by decide) (1:K)
  let v : SL(4,K) := HS.AlmostSimple.FieldRankOne.elementary (K:=K) (n:=4) 1 2 (by decide) (1:K)
  refine ⟨g, ?_⟩
  intro h1
  have hcent : kleinSLComm (K:=K) g ∈ Subgroup.center (commutator (orth (kleinQ (K:=K)))) :=
    (QuotientGroup.eq_one_iff (kleinSLComm (K:=K) g)).mp h1
  have hcg : (kleinSLComm (K:=K) g) * (kleinSLComm (K:=K) v) =
      (kleinSLComm (K:=K) v) * (kleinSLComm (K:=K) g) :=
    ((Subgroup.mem_center_iff.mp hcent) (kleinSLComm (K:=K) v)).symm
  have hcm : kleinSLComm (K:=K) ⁅g, v⁆ = 1 := by
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr hcg
  have hEq : ⁅g, v⁆ = HS.AlmostSimple.FieldRankOne.elementary (K:=K) (n:=4) 0 2 (by decide) (1:K) := by
    simpa [g, v] using commutator_elementary_four (K:=K) (0 : Fin 4) (2 : Fin 4) (1 : Fin 4)
      (by decide) (by decide) (by decide) (1:K)
  rw [hEq] at hcm
  let w0 : KleinW (K:=K) :=
    exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![kleinburgh (K:=K) 1, kleinburgh (K:=K) 2] i)
  have hx := congrArg (fun z : commutator (orth (kleinQ (K:=K))) =>
      ((z.val : orth (kleinQ (K:=K))).val) w0) hcm
  change (((((kleinSLComm (K:=K)
        (HS.AlmostSimple.FieldRankOne.elementary (K:=K) (n:=4) 0 2 (by decide) (1:K))).val :
          orth (kleinQ (K:=K))).val) w0)) = w0 at hx
  have hleft : (((((kleinSLComm (K:=K)
        (HS.AlmostSimple.FieldRankOne.elementary (K:=K) (n:=4) 0 2 (by decide) (1:K))).val :
          orth (kleinQ (K:=K))).val) w0)) =
      kleinLin (K:=K) (HS.AlmostSimple.FieldRankOne.elementary (K:=K) (n:=4) 0 2 (by decide) (1:K)).val w0 := by
    change (exteriorPower.map 2 ((SpecialLinearGroup.toLin'
      (HS.AlmostSimple.FieldRankOne.elementary (K:=K) (n:=4) 0 2 (by decide) (1:K)) :
        KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K))) w0) = _
    rw [SpecialLinearGroup.toLin'_to_linearMap]
    rfl
  rw [hleft] at hx
  change kleinLin (K:=K) (HS.AlmostSimple.FieldRankOne.elementary (K:=K) (n:=4) 0 2 (by decide) (1:K)).val
    (exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![kleinburgh (K:=K) 1, kleinburgh (K:=K) 2] i)) =
    exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![kleinburgh (K:=K) 1, kleinburgh (K:=K) 2] i) at hx
  exact kleinLin_elementary_02_iota_ne (K:=K) hx

lemma kleinPSLToProject_ne_one :
    ∃ x : PSL(4,K), kleinPSLToProject (K:=K) x ≠ 1 := by
  obtain ⟨g, hg⟩ := kleinProjHom_ne_one (K:=K)
  refine ⟨HS.AlmostSimple.FieldRankOne.project 4 g, ?_⟩
  rwa [kleinPSLToProject_project]

lemma kleinPSLHom_ne_one {E : Type} [AddCommGroup E] [Module K E] [Finite E]
    (Q : QuadraticForm K E) (hs : Module.finrank K E = 0) :
    ∃ x : PSL(4,K), kleinPSLHom (K:=K) Q hs x ≠ 1 := by
  obtain ⟨x, hx⟩ := kleinPSLToProject_ne_one (K:=K)
  refine ⟨x, ?_⟩
  intro h
  apply hx
  have h2 : (projectCongr (kleinOrthEquiv (K:=K) Q hs)).toMonoidHom
      (kleinPSLToProject (K:=K) x) = 1 := h
  have h3 := congrArg (fun y => (projectCongr (kleinOrthEquiv (K:=K) Q hs)).symm y) h2
  simpa using h3

lemma kleinPSLHom_injective {E : Type} [AddCommGroup E] [Module K E] [Finite E]
    (Q : QuadraticForm K E) (hs : Module.finrank K E = 0) :
    Function.Injective (kleinPSLHom (K:=K) Q hs) := by
  haveI : IsSimpleGroup (PSL(4,K)) :=
    HS.AlmostSimple.FieldRankOne.projective_field_isSimpleGroup (K:=K) (n:=4) (by decide)
  rw [← MonoidHom.ker_eq_bot_iff]
  rcases (inferInstance : (kleinPSLHom (K:=K) Q hs).ker.Normal).eq_bot_or_eq_top with h | h
  · exact h
  · exfalso
    obtain ⟨x, hx⟩ := kleinPSLHom_ne_one (K:=K) Q hs
    have hxmem : x ∈ (kleinPSLHom (K:=K) Q hs).ker := by rw [h]; trivial
    exact hx (by simpa using hxmem)

noncomputable def psl_equiv_of_klein {E : Type} [Finite K] [AddCommGroup E] [Module K E] [Finite E]
    (Q : QuadraticForm K E) (h : Q.Anisotropic) (hs : Module.finrank K E = 0)
    (N : Type) [Group N] [Finite N] [IsSimpleGroup N]
    (e : N ≃* POmega Q 3)
    (hord : total (Nat.card K) 0 3 < floorIndex (Nat.card K) 0 3 * Nat.card (PSL(4,K))) :
    N ≃* PSL(4,K) := by
  let φ : PSL(4,K) →* POmega Q 3 := kleinPSLHom (K:=K) Q hs
  have hφinj : Function.Injective φ := kleinPSLHom_injective (K:=K) Q hs
  let ψ : PSL(4,K) →* N := e.symm.toMonoidHom.comp φ
  have hψinj : Function.Injective ψ := by
    intro x y hxy
    exact hφinj (e.symm.injective hxy)
  have htop : ψ.range = ⊤ := by
    by_contra hne
    let H : Subgroup N := ψ.range
    have hH : H ≠ ⊤ := hne
    have hi : floorIndex (Nat.card K) 0 3 <= H.index :=
      residual_index (Q:=Q) (d:=3) h hs (by decide)
        (by intro h1; exact absurd h1 (by decide)) (by decide) e H hH
    have hcardH : Nat.card H = Nat.card (PSL(4,K)) := by
      have hHrange : H = ψ.range := rfl
      rw [hHrange]
      exact Nat.card_range_of_injective hψinj
    have ho : Nat.card (POmega Q 3) ∣ total (Nat.card K) 0 3 :=
      project_order_dvd Q h hs (by decide) (by intro h1; exact absurd h1 (by decide)) 3
    have hdv : Nat.card N ∣ total (Nat.card K) 0 3 :=
      (Nat.card_congr e.toEquiv).dvd.trans ho
    have hle : Nat.card N ≤ total (Nat.card K) 0 3 := by
      apply Nat.le_of_dvd _ hdv
      rw [← exact_order Q h hs (by decide) (by intro h1; exact absurd h1 (by decide)) 3]
      exact Nat.card_pos
    have hNlt : Nat.card N < floorIndex (Nat.card K) 0 3 * Nat.card (PSL(4,K)) :=
      lt_of_le_of_lt hle hord
    have hmul : Nat.card H * H.index < Nat.card H * floorIndex (Nat.card K) 0 3 := by
      calc Nat.card H * H.index = Nat.card N := Subgroup.card_mul_index H
        _ < floorIndex (Nat.card K) 0 3 * Nat.card (PSL(4,K)) := hNlt
        _ = Nat.card H * floorIndex (Nat.card K) 0 3 := by rw [hcardH, mul_comm]
    exact not_lt_of_ge hi (Nat.lt_of_mul_lt_mul_left hmul)
  have hsurj : Function.Surjective ψ := MonoidHom.range_eq_top.mp htop
  exact (MulEquiv.ofBijective ψ ⟨hψinj, hsurj⟩).symm

#print axioms kleinPSLHom_injective
#print axioms psl_equiv_of_klein

end
end HS.AlmostSimple.Quadratic
