module

public import Witness.QuadSplitFormDichotomy
public import Witness.QuadSplitOrbitClass
public import Witness.QuadSplitOrbitSepCharTwo

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement Pointwise
open QuadraticMap
namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section ConjClass

variable {A : Type} [Group A]

/-- The conjugacy class of a subgroup. -/
def conjClass (H : Subgroup A) : Set (Subgroup A) :=
  {K | ∃ a : A, K = H.map (MulAut.conj a).toMonoidHom}

theorem map_conj_one (H : Subgroup A) :
    H.map (MulAut.conj (1 : A)).toMonoidHom = H := by
  have h : (MulAut.conj (1 : A)).toMonoidHom = MonoidHom.id A := by
    ext x
    simp
  rw [h, Subgroup.map_id]

theorem mem_conjClass_self (H : Subgroup A) : H ∈ conjClass H :=
  ⟨1, (map_conj_one H).symm⟩

theorem map_conj_comp (H : Subgroup A) (a b : A) :
    (H.map (MulAut.conj a).toMonoidHom).map (MulAut.conj b).toMonoidHom =
      H.map (MulAut.conj (b * a)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

theorem map_conj_inv_cancel (H : Subgroup A) (a : A) :
    (H.map (MulAut.conj a).toMonoidHom).map (MulAut.conj a⁻¹).toMonoidHom = H := by
  rw [map_conj_comp]
  rw [show a⁻¹ * a = 1 from inv_mul_cancel a]
  exact map_conj_one H

theorem map_conj_map (H : Subgroup A) (F : MulAut A) (a : A) :
    (H.map (MulAut.conj a).toMonoidHom).map F.toMonoidHom =
      (H.map F.toMonoidHom).map (MulAut.conj (F a)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply, map_mul, map_inv]

theorem smul_subgroup_eq_map (F : MulAut A) (H : Subgroup A) :
    F • H = H.map F.toMonoidHom := by
  rw [Subgroup.pointwise_smul_def]
  congr 1

theorem map_smul_conjClass (H : Subgroup A) (F : MulAut A) :
    F • conjClass H = conjClass (H.map F.toMonoidHom) := by
  ext K
  constructor
  · intro hK
    obtain ⟨L, hL, rfl⟩ := hK
    change F • L ∈ conjClass (H.map F.toMonoidHom)
    rw [smul_subgroup_eq_map]
    obtain ⟨a, rfl⟩ := hL
    exact ⟨F a, map_conj_map H F a⟩
  · intro hK
    obtain ⟨b, hb⟩ := hK
    rw [hb]
    refine ⟨H.map (MulAut.conj (F⁻¹ b)).toMonoidHom, ⟨F⁻¹ b, rfl⟩, ?_⟩
    change F • (H.map (MulAut.conj (F⁻¹ b)).toMonoidHom) = _
    rw [smul_subgroup_eq_map, map_conj_map]
    have hbb : F (F⁻¹ b) = b := by
      have h := congrArg (fun g : MulAut A => g b) (mul_inv_cancel F)
      simpa using h
    rw [hbb]

theorem conjClass_eq_iff {H K : Subgroup A} :
    conjClass K = conjClass H ↔ K ∈ conjClass H := by
  constructor
  · intro h
    rw [← h]
    exact mem_conjClass_self K
  · rintro ⟨a, rfl⟩
    ext L
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b * a, map_conj_comp H a b⟩
    · rintro ⟨c, rfl⟩
      refine ⟨c * a⁻¹, ?_⟩
      rw [map_conj_comp, show c * a⁻¹ * a = c from by group]

end ConjClass

section Split

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
variable (Q : QuadraticForm K E)

/-- The stabilizer in `MulAut (POmega Q 4)` of the conjugacy class of the
point-translation subgroup is the range of the similitudes homomorphism. -/
theorem stabilizer_conjClass_splitPointClass (ha : Q.Anisotropic) :
    MulAction.stabilizer (MulAut (POmega Q 4)) (conjClass (splitPointClass Q)) =
      (simAutHom (form Q 4)).range := by
  ext F
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro hF
    rw [map_smul_conjClass] at hF
    have hmem : (splitPointClass Q).map F.toMonoidHom ∈ conjClass (splitPointClass Q) := by
      rw [← hF]
      exact mem_conjClass_self _
    obtain ⟨a, ha'⟩ := hmem
    have hconj : ((splitPointClass Q).map F.toMonoidHom).map
        (MulAut.conj a⁻¹).toMonoidHom = splitPointClass Q := by
      rw [ha']
      exact map_conj_inv_cancel _ a
    exact (splitPointClass_stabilizer_iff_similitude Q ha F).mp ⟨a⁻¹, hconj⟩
  · intro hF
    obtain ⟨A, rfl⟩ := hF
    rw [map_smul_conjClass]
    apply conjClass_eq_iff.mpr
    obtain ⟨a, ha'⟩ :=
      (splitPointClass_stabilizer_iff_similitude Q ha (simAutHom (form Q 4) A)).mpr ⟨A, rfl⟩
    have h1 : (((splitPointClass Q).map (simAutHom (form Q 4) A).toMonoidHom).map
        (MulAut.conj a).toMonoidHom).map (MulAut.conj a⁻¹).toMonoidHom =
        ((splitPointClass Q).map (MulAut.conj a⁻¹).toMonoidHom) :=
      congrArg (fun K : Subgroup (POmega Q 4) => K.map (MulAut.conj a⁻¹).toMonoidHom) ha'
    rw [map_conj_inv_cancel] at h1
    exact ⟨a⁻¹, h1⟩

/-- The index of `simOuter Q 4` is the cardinality of the orbit of the
conjugacy class of the point-translation subgroup under the automorphism
group. -/
theorem simOuter_index_eq_orbit_ncard (ha : Q.Anisotropic) :
    (simOuter Q 4).index =
      (MulAction.orbit (MulAut (POmega Q 4)) (conjClass (splitPointClass Q))).ncard := by
  rw [← MulAction.index_stabilizer (MulAut (POmega Q 4)) (conjClass (splitPointClass Q)),
    stabilizer_conjClass_splitPointClass Q ha]
  have hrange : simOuter Q 4 =
      ((simAutHom (form Q 4)).range).map (QuotientGroup.mk' (innerAut (POmega Q 4))) := by
    unfold simOuter
    rw [MonoidHom.range_comp]
  rw [hrange]
  have hker : (QuotientGroup.mk' (innerAut (POmega Q 4))).ker ≤ (simAutHom (form Q 4)).range := by
    rw [QuotientGroup.ker_mk']
    intro F hF
    rw [innerAut, MonoidHom.mem_range] at hF
    obtain ⟨x, rfl⟩ := hF
    obtain ⟨g, rfl⟩ :=
      QuotientGroup.mk'_surjective (Subgroup.center (Omega (form Q 4))) x
    exact ⟨orthSemiSim g.val, simAutHom_omega g⟩
  exact Subgroup.index_map_eq ((simAutHom (form Q 4)).range)
    (f := QuotientGroup.mk' (innerAut (POmega Q 4)))
    (QuotientGroup.mk'_surjective _) hker

end Split

section GroupTransport

variable {A B : Type} [Group A] [Group B]

/-- The bijection of subgroup lattices induced by a group isomorphism. -/
def subgroupMapEquiv (φ : A ≃* B) : Subgroup A ≃ Subgroup B where
  toFun K := K.map φ.toMonoidHom
  invFun K := K.map φ.symm.toMonoidHom
  left_inv K := by
    show (K.map φ.toMonoidHom).map φ.symm.toMonoidHom = K
    rw [Subgroup.map_map]
    have h : φ.symm.toMonoidHom.comp φ.toMonoidHom = MonoidHom.id A := by
      ext x
      simp
    rw [h, Subgroup.map_id]
  right_inv K := by
    show (K.map φ.symm.toMonoidHom).map φ.toMonoidHom = K
    rw [Subgroup.map_map]
    have h : φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id B := by
      ext x
      simp
    rw [h, Subgroup.map_id]

theorem subgroupMapEquiv_map (φ : A ≃* B) (K : Subgroup A) (F : MulAut A) :
    subgroupMapEquiv φ (K.map F.toMonoidHom) =
      (subgroupMapEquiv φ K).map (MulAut.congr φ F).toMonoidHom := by
  show (K.map F.toMonoidHom).map φ.toMonoidHom =
    (K.map φ.toMonoidHom).map (MulAut.congr φ F).toMonoidHom
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.congr]

theorem mulAut_congr_conj (φ : A ≃* B) (a : A) :
    MulAut.congr φ (MulAut.conj a) = MulAut.conj (φ a) := by
  ext x
  simp [MulAut.congr, MulAut.conj_apply, map_mul, map_inv]

theorem conjClass_subgroupMapEquiv (φ : A ≃* B) (K : Subgroup A) :
    Equiv.setCongr (subgroupMapEquiv φ) (conjClass K) =
      conjClass (subgroupMapEquiv φ K) := by
  ext L
  constructor
  · rintro ⟨M, hM, rfl⟩
    obtain ⟨a, rfl⟩ := hM
    refine ⟨φ a, ?_⟩
    rw [subgroupMapEquiv_map, mulAut_congr_conj]
  · intro hL
    obtain ⟨b, rfl⟩ := hL
    refine ⟨K.map (MulAut.conj (φ.symm b)).toMonoidHom, ⟨φ.symm b, rfl⟩, ?_⟩
    rw [subgroupMapEquiv_map, mulAut_congr_conj]
    congr 1
    simp

theorem subgroupMapEquiv_smul_conjClass (φ : A ≃* B) (K : Subgroup A) (F : MulAut A) :
    Equiv.setCongr (subgroupMapEquiv φ) (F • conjClass K) =
      MulAut.congr φ F • conjClass (subgroupMapEquiv φ K) := by
  rw [map_smul_conjClass, map_smul_conjClass, conjClass_subgroupMapEquiv φ, subgroupMapEquiv_map]

theorem orbit_ncard_subgroupMapEquiv (φ : A ≃* B) (K : Subgroup A) :
    (MulAction.orbit (MulAut A) (conjClass K)).ncard =
      (MulAction.orbit (MulAut B) (conjClass (subgroupMapEquiv φ K))).ncard := by
  let Φs : Set (Subgroup A) ≃ Set (Subgroup B) :=
    Equiv.setCongr (subgroupMapEquiv φ)
  let S : Set (Set (Subgroup A)) := MulAction.orbit (MulAut A) (conjClass K)
  let T : Set (Set (Subgroup B)) :=
    MulAction.orbit (MulAut B) (conjClass (subgroupMapEquiv φ K))
  have horb : Equiv.setCongr Φs S = T := by
    ext L
    constructor
    · rintro ⟨M, ⟨F, rfl⟩, rfl⟩
      refine ⟨MulAut.congr φ F, ?_⟩
      change MulAut.congr φ F • conjClass (subgroupMapEquiv φ K) = Φs (F • conjClass K)
      exact (subgroupMapEquiv_smul_conjClass φ K F).symm
    · rintro ⟨F', rfl⟩
      refine ⟨(MulAut.congr φ).symm F' • conjClass K,
        ⟨(MulAut.congr φ).symm F', rfl⟩, ?_⟩
      change Φs ((MulAut.congr φ).symm F' • conjClass K) =
        F' • conjClass (subgroupMapEquiv φ K)
      rw [subgroupMapEquiv_smul_conjClass φ K ((MulAut.congr φ).symm F')]
      rw [MulEquiv.apply_symm_apply]
  change S.ncard = T.ncard
  rw [← horb]
  refine Set.ncard_congr
    (s := S)
    (t := Equiv.setCongr Φs S)
    (fun x _ => Φs x) ?_ ?_ ?_
  · intro x hx
    exact ⟨x, hx, rfl⟩
  · intro x y _ _ hxy
    exact Φs.injective hxy
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, rfl⟩

end GroupTransport

section PlaneTransport

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
variable (Q : QuadraticForm K E)

/-- The orbit of the point-translation conjugacy class has the same
cardinality when computed in the plane model `AxisGroup (form Q 3)`. -/
theorem orbit_ncard_plane (ha : Q.Anisotropic) :
    (MulAction.orbit (MulAut (POmega Q 4)) (conjClass (splitPointClass Q))).ncard =
      (MulAction.orbit (MulAut (AxisGroup (form Q 3)))
        (conjClass (pointGroup (form Q 3) (twoPairs_form Q 1)))).ncard := by
  let e := planeEquiv (K := K) (E := E) 3
  let hform : ∀ x : Space K E 4, plane (form Q 3) (e x) = form Q 4 x :=
    fun x => planeEquiv_form Q 3 x
  let ec := changeOrth (form Q 4) (plane (form Q 3)) e hform
  let φ : POmega Q 4 ≃* AxisGroup (form Q 3) :=
    orthProjectCongr (form Q 4) (plane (form Q 3)) ec
  have h1 := orbit_ncard_subgroupMapEquiv φ
    (subgroupMapEquiv φ.symm (pointGroup (form Q 3) (twoPairs_form Q 1)))
  have hU : subgroupMapEquiv φ (subgroupMapEquiv φ.symm
      (pointGroup (form Q 3) (twoPairs_form Q 1))) =
      pointGroup (form Q 3) (twoPairs_form Q 1) := by
    rw [show subgroupMapEquiv φ.symm (pointGroup (form Q 3) (twoPairs_form Q 1)) =
      (subgroupMapEquiv φ).symm (pointGroup (form Q 3) (twoPairs_form Q 1)) from rfl]
    exact (subgroupMapEquiv φ).apply_symm_apply _
  rw [hU] at h1
  exact h1

/-- The index of `simOuter Q 4` equals the number of points in the orbit of
the point-translation conjugacy class in the plane model. -/
theorem simOuter_index_eq_orbit_plane_ncard (ha : Q.Anisotropic) :
    (simOuter Q 4).index =
      (MulAction.orbit (MulAut (AxisGroup (form Q 3)))
        (conjClass (pointGroup (form Q 3) (twoPairs_form Q 1)))).ncard := by
  rw [simOuter_index_eq_orbit_ncard Q ha, orbit_ncard_plane Q ha]

/-- Every point of the orbit of the point-translation class in the plane model
is either that class itself or the class of the image under `bar` of the
pointwise stabilizer of a maximal totally singular four-space. -/
theorem orbit_plane_subset (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0) :
    ∀ C ∈ MulAction.orbit (MulAut (AxisGroup (form Q 3)))
        (conjClass (pointGroup (form Q 3) (twoPairs_form Q 1))),
      C = conjClass (pointGroup (form Q 3) (twoPairs_form Q 1)) ∨
      ∃ (P : Subgroup (Omega (plane (form Q 3))))
        (W : Submodule K (PlaneSpace K (Space K E 3))),
        IsPGroup (ringChar K) P ∧ Module.finrank K W = 4 ∧
        (∀ w ∈ W, plane (form Q 3) w = 0) ∧
        (∀ v, v ∈ W ↔ v ∈ fixedSpace (plane (form Q 3)) P ∧ plane (form Q 3) v = 0) ∧
        P.map (Omega (plane (form Q 3))).subtype = pointwiseStabilizer (plane (form Q 3)) W ∧
        C = conjClass (P.map (bar (plane (form Q 3)))) := by
  intro C hC
  obtain ⟨F, rfl⟩ := hC
  simp only [map_smul_conjClass]
  obtain h1 | ⟨P, W, hm, hp, h4, hwtot, hwfix, hpfix⟩ :=
    split_stabilize_or_pointwise (Q := Q) ha hfin F
  · left
    obtain ⟨a, ha'⟩ := h1
    apply conjClass_eq_iff.mpr
    refine ⟨a⁻¹, ?_⟩
    have h : (((pointGroup (form Q 3) (twoPairs_form Q 1)).map F.toMonoidHom).map
          (MulAut.conj a).toMonoidHom).map (MulAut.conj a⁻¹).toMonoidHom =
        (pointGroup (form Q 3) (twoPairs_form Q 1)).map
          (MulAut.conj a⁻¹).toMonoidHom :=
      congrArg (fun K : Subgroup (AxisGroup (form Q 3)) =>
        K.map (MulAut.conj a⁻¹).toMonoidHom) ha'
    rw [map_conj_inv_cancel] at h
    exact h
  · right
    exact ⟨P, W, hp, h4, hwtot, hwfix, hpfix, by rw [← hm]⟩

#print axioms conjClass
#print axioms map_smul_conjClass
#print axioms conjClass_eq_iff
#print axioms stabilizer_conjClass_splitPointClass
#print axioms simOuter_index_eq_orbit_ncard
#print axioms subgroupMapEquiv
#print axioms subgroupMapEquiv_map
#print axioms mulAut_congr_conj
#print axioms conjClass_subgroupMapEquiv
#print axioms subgroupMapEquiv_smul_conjClass
#print axioms orbit_ncard_subgroupMapEquiv
#print axioms orbit_ncard_plane
#print axioms simOuter_index_eq_orbit_plane_ncard
#print axioms orbit_plane_subset


end PlaneTransport

section PlaneModelTransport

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
variable (Q : QuadraticForm K E)

private abbrev pe (K E : Type) [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E] :
    Space K E 4 ≃ₗ[K] PlaneSpace K (Space K E 3) := planeEquiv (K := K) (E := E) 3

private theorem pe_form (Q : QuadraticForm K E) (x : Space K E 4) :
    plane (form Q 3) (pe K E x) = form Q 4 x :=
  planeEquiv_form Q 3 x

private abbrev ecPlane (Q : QuadraticForm K E) :
    orth (form Q 4) ≃* orth (plane (form Q 3)) :=
  changeOrth (form Q 4) (plane (form Q 3)) (pe K E) (fun x => pe_form Q x)

private theorem omegaCongr_ec_val (Q : QuadraticForm K E) (g : Omega (form Q 4))
    (x : Space K E 4) :
    (omegaCongr (form Q 4) (plane (form Q 3)) (ecPlane Q) g).val.val (pe K E x) = pe K E (g.val.val x) := by
  rw [omegaCongr_val]
  change ((ecPlane Q) g.val).val (pe K E x) = _
  rw [changeOrth_apply]
  simp

private theorem map_pe_cancel (S : Submodule K (Space K E 4)) :
    (S.map (pe K E).toLinearMap).map (pe K E).symm.toLinearMap = S := by
  rw [← Submodule.map_comp]
  have hcomp : (pe K E).symm.toLinearMap.comp (pe K E).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact (pe K E).symm_apply_apply x
  rw [hcomp, Submodule.map_id]

private theorem map_pe_injective {S T : Submodule K (Space K E 4)}
    (h : S.map (pe K E).toLinearMap = T.map (pe K E).toLinearMap) : S = T := by
  have h' : (S.map (pe K E).toLinearMap).map (pe K E).symm.toLinearMap =
      (T.map (pe K E).toLinearMap).map (pe K E).symm.toLinearMap :=
    congrArg (fun U : Submodule K (PlaneSpace K (Space K E 3)) =>
      U.map (pe K E).symm.toLinearMap) h
  rwa [map_pe_cancel, map_pe_cancel] at h'

/-- `orbitSet` is transported from the paired model to the plane model along
the plane equivalence. -/
theorem orbitSet_map_plane_iff (W W' : Submodule K (Space K E 4)) :
    W'.map (pe K E).toLinearMap ∈
      orbitSet (plane (form Q 3)) (W.map (pe K E).toLinearMap) ↔
    W' ∈ orbitSet (form Q 4) W := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨(omegaCongr (form Q 4) (plane (form Q 3)) (ecPlane Q)).symm h, ?_⟩
    have hval : ∀ x : Space K E 4, h.val.val (pe K E x) = pe K E
        (((omegaCongr (form Q 4) (plane (form Q 3)) (ecPlane Q)).symm h).val.val x) := by
      intro x
      have hh' := omegaCongr_ec_val Q ((omegaCongr (form Q 4) (plane (form Q 3)) (ecPlane Q)).symm h) x
      rwa [show omegaCongr (form Q 4) (plane (form Q 3)) (ecPlane Q) ((omegaCongr (form Q 4) (plane (form Q 3)) (ecPlane Q)).symm h) = h from
        MulEquiv.apply_symm_apply _ h] at hh'
    have hEq : (W.map ((omegaCongr (form Q 4) (plane (form Q 3)) (ecPlane Q)).symm h).val.val.toLinearMap).map
        (pe K E).toLinearMap = (W.map (pe K E).toLinearMap).map h.val.val.toLinearMap := by
      rw [← Submodule.map_comp, ← Submodule.map_comp]
      congr 1
    have hinj : (W.map ((omegaCongr (form Q 4) (plane (form Q 3)) (ecPlane Q)).symm h).val.val.toLinearMap).map
        (pe K E).toLinearMap = W'.map (pe K E).toLinearMap := by
      rw [hEq]
      exact hh.symm
    exact (map_pe_injective hinj).symm
  · rintro ⟨g, rfl⟩
    refine ⟨omegaCongr (form Q 4) (plane (form Q 3)) (ecPlane Q) g, ?_⟩
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro x
    exact (omegaCongr_ec_val Q g x).symm


/-- The full orthogonal group of the plane model acts transitively on maximal
totally singular four-spaces. -/
theorem plane_orth_transitive (Q : QuadraticForm K E)
    (hfin : Module.finrank K E = 0)
    {W W' : Submodule K (PlaneSpace K (Space K E 3))}
    (hW : ∀ x ∈ W, plane (form Q 3) x = 0)
    (hW' : ∀ x ∈ W', plane (form Q 3) x = 0)
    (hWd : Module.finrank K W = 4) (hW'd : Module.finrank K W' = 4) :
    ∃ g : orth (plane (form Q 3)),
      W.map ((g : PlaneSpace K (Space K E 3) ≃ₗ[K] PlaneSpace K (Space K E 3)) :
        PlaneSpace K (Space K E 3) →ₗ[K] PlaneSpace K (Space K E 3)) = W' := by
  have hnd : Nondeg (plane (form Q 3)) := nondeg_plane_three_of_finrank_zero Q hfin
  have hV : Module.finrank K (PlaneSpace K (Space K E 3)) = 2 * 4 := by
    change Module.finrank K (K × K × Space K E 3) = 2 * 4
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      space_finrank (K := K) (E := E) 3, hfin]
  exact orth_transitive_max_total_singular (K := K) 4 (plane (form Q 3)) hnd hV W W' hW hW' hWd hW'd

/-- The derived orthogonal index of the plane model equals that of the paired
model. -/
theorem omega_index_plane_eq (Q : QuadraticForm K E) :
    (Omega (plane (form Q 3))).index = (Omega (form Q 4)).index := by
  have hmap : Omega (plane (form Q 3)) = (Omega (form Q 4)).map (ecPlane Q).toMonoidHom := by
    show commutator (orth (plane (form Q 3))) = _
    rw [show Omega (form Q 4) = commutator (orth (form Q 4)) from rfl, map_commutator_eq,
      MonoidHom.range_eq_top.mpr (ecPlane Q).surjective]
    rfl
  rw [hmap]
  exact Subgroup.index_map_equiv (H := Omega (form Q 4)) (ecPlane Q)

/-- In characteristic two the plane model has derived index at most two. -/
theorem omega_index_plane_le_two_of_char_two (Q : QuadraticForm K E)
    (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0) (h2 : (2 : K) = 0) :
    (Omega (plane (form Q 3))).index ≤ 2 := by
  rw [omega_index_plane_eq Q]
  by_cases hK2 : Nat.card K = 2
  · exact omega_index_form_le_two_of_card_zero hK2 hfin ha (d := 4) (by omega)
  · have hb := omega_index_form_le (Q := Q) ha (4 - 2)
    rw [show 4 - 2 + 2 = 4 by omega] at hb
    exact hb.trans (form_two_index_le_two_of_char_two (Q := Q) (s := 0) ha hfin (by omega)
      (fun h1 => by omega) h2 (fun hh => hK2 hh.1))

/-- In odd characteristic the plane model has derived index dividing four. -/
theorem omega_index_plane_dvd_four_of_odd (Q : QuadraticForm K E)
    (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0) (h2 : (2 : K) ≠ 0) :
    (Omega (plane (form Q 3))).index ∣ 4 := by
  rw [omega_index_plane_eq Q]
  exact omega_index_form_dvd_four_of_odd (Q := Q) (s := 0) ha hfin (by omega)
    (fun h1 => by omega) h2 (d := 4) (by omega)

/-- In odd characteristic the plane model has derived index at most four. -/
theorem omega_index_plane_le_four_of_odd (Q : QuadraticForm K E)
    (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0) (h2 : (2 : K) ≠ 0) :
    (Omega (plane (form Q 3))).index ≤ 4 := by
  rw [omega_index_plane_eq Q]
  exact omega_index_form_le_four_of_odd (Q := Q) (s := 0) ha hfin (by omega)
    (fun h1 => by omega) h2 (d := 4) (by omega)

/-- In odd characteristic the plane model has two maximal totally singular
four-spaces in different derived orbits. -/
theorem exists_separated_plane_of_odd (Q : QuadraticForm K E)
    (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0) (h2 : (2 : K) ≠ 0) :
    ∃ W W' : Submodule K (PlaneSpace K (Space K E 3)),
      (∀ x ∈ W, plane (form Q 3) x = 0) ∧ Module.finrank K W = 4 ∧
      (∀ x ∈ W', plane (form Q 3) x = 0) ∧ Module.finrank K W' = 4 ∧
      W' ∉ orbitSet (plane (form Q 3)) W := by
  obtain ⟨W, W', hWtot, hWfin, hW'tot, hW'fin, hsep⟩ :=
    exists_separated_max_total_singular_of_odd (Q := Q) ha hfin h2
  refine ⟨W.map (pe K E).toLinearMap, W'.map (pe K E).toLinearMap,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact (pe_form Q y).trans (hWtot y hy)
  · rw [LinearEquiv.finrank_map_eq, hWfin]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact (pe_form Q y).trans (hW'tot y hy)
  · rw [LinearEquiv.finrank_map_eq, hW'fin]
  · intro hmem
    exact hsep ((orbitSet_map_plane_iff Q W W').mp hmem)

/-- In characteristic two the plane model has two maximal totally singular
four-spaces in different derived orbits. -/
theorem exists_separated_plane_char_two (Q : QuadraticForm K E)
    (ha : Q.Anisotropic) (hfin : Module.finrank K E = 0) (h2 : (2 : K) = 0) :
    ∃ W W' : Submodule K (PlaneSpace K (Space K E 3)),
      (∀ x ∈ W, plane (form Q 3) x = 0) ∧ Module.finrank K W = 4 ∧
      (∀ x ∈ W', plane (form Q 3) x = 0) ∧ Module.finrank K W' = 4 ∧
      W' ∉ orbitSet (plane (form Q 3)) W := by
  letI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)
  obtain ⟨W, W', hWtot, hWfin, hW'tot, hW'fin, hsep⟩ :=
    exists_separated_max_total_singular_char_two (Q := Q) ha hfin
  refine ⟨W.map (pe K E).toLinearMap, W'.map (pe K E).toLinearMap,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact (pe_form Q y).trans (hWtot y hy)
  · rw [LinearEquiv.finrank_map_eq, hWfin]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact (pe_form Q y).trans (hW'tot y hy)
  · rw [LinearEquiv.finrank_map_eq, hW'fin]
  · intro hmem
    exact hsep ((orbitSet_map_plane_iff Q W W').mp hmem)

#print axioms orbitSet_map_plane_iff
#print axioms plane_orth_transitive
#print axioms omega_index_plane_eq
#print axioms omega_index_plane_le_two_of_char_two
#print axioms omega_index_plane_dvd_four_of_odd
#print axioms omega_index_plane_le_four_of_odd
#print axioms exists_separated_plane_of_odd
#print axioms exists_separated_plane_char_two

end PlaneModelTransport
end
end HS.AlmostSimple.Quadratic

