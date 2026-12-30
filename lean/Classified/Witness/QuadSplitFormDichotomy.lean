module

public import Witness.QuadSplitDichotomy
public import Witness.QuadSplitStabilizer
public import Witness.QuadSplitOrbitSep

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
open QuadraticMap
namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]

/-- The point-translation class of the split eight-dimensional paired model,
transported through the plane equivalence to `POmega Q 4`. -/
def splitPointClass (Q : QuadraticForm K E) : Subgroup (POmega Q 4) :=
  (pointGroup (form Q 3) (twoPairs_form Q 1)).map
    (orthProjectCongr (form Q 4) (plane (form Q 3))
      (changeOrth (form Q 4) (plane (form Q 3))
        (planeEquiv (K := K) (E := E) 3)
        (fun x => planeEquiv_form Q 3 x))).symm.toMonoidHom

/-- The recognition dichotomy for automorphisms of `POmega Q 4`: in the
split eight-dimensional case every automorphism either comes from a semilinear
similitude, or carries the point-translation class to the image of the
pointwise stabilizer of a maximal totally singular four-space (described in
the `Space K E 4` coordinates). -/
theorem split_form_aut_or_pointwise (Q : QuadraticForm K E) (ha : Q.Anisotropic)
    (hfin : Module.finrank K E = 0) (F : MulAut (POmega Q 4)) :
    (∃ A : SemiSim (form Q 4), simAutHom (form Q 4) A = F) ∨
    ∃ (P : Subgroup (Omega (form Q 4))) (W : Submodule K (Space K E 4)),
      IsPGroup (ringChar K) P ∧ Module.finrank K W = 4 ∧
      (∀ w ∈ W, form Q 4 w = 0) ∧
      (∀ v, v ∈ W ↔ v ∈ fixedSpace (form Q 4) P ∧ form Q 4 v = 0) ∧
      P.map (Omega (form Q 4)).subtype = pointwiseStabilizer (form Q 4) W ∧
      P.map (bar (form Q 4)) = (splitPointClass Q).map F.toMonoidHom := by
  classical
  let R := plane (form Q 3)
  let e := planeEquiv (K := K) (E := E) 3
  have hform : ∀ x : Space K E 4, R (e x) = form Q 4 x := fun x => planeEquiv_form Q 3 x
  let ec := changeOrth (form Q 4) R e hform
  let φ := orthProjectCongr (form Q 4) R ec
  let om := omegaCongr (form Q 4) R ec
  let Fo := conjAut φ F
  have ec_apply : ∀ (g : orth (form Q 4)) (y : PlaneSpace K (Space K E 3)),
      (ec g).val y = e (g.val (e.symm y)) := fun g y => rfl
  obtain h1 | h2 := split_stabilize_or_pointwise (Q := Q) ha hfin Fo
  · left
    exact split_pointGroup_stabilizer_is_similitude (Q := Q) ha F h1
  · obtain ⟨P, W, hm, hp, h4, hwtot, hwfix, hpfix⟩ := h2
    right
    let P' : Subgroup (Omega (form Q 4)) := P.map om.symm.toMonoidHom
    let W' : Submodule K (Space K E 4) := W.comap e.toLinearMap
    have hkey : ∀ (p : Omega R) (x : Space K E 4),
        p.val.val (e x) = e ((om.symm p).val.val x) := by
      intro p x
      have hval : p.val = ec (om.symm p).val := by
        have h := omegaCongr_val (Q := form Q 4) (R := R) (e := ec) (g := om.symm p)
        rw [← h]
        exact (congrArg (fun z : Omega R => z.val)
          (MulEquiv.apply_symm_apply om p)).symm
      rw [hval]
      rw [ec_apply]
      rw [e.symm_apply_apply]
    have hfix_iff : ∀ (p : Omega R) (v : Space K E 4),
        (om.symm p).val.val v = v ↔ p.val.val (e v) = e v := by
      intro p v
      rw [hkey p v]
      constructor
      · intro h
        rw [h]
      · intro h
        exact e.injective h
    have hPW : ∀ (h : orth (form Q 4)),
        h ∈ P'.map (Omega (form Q 4)).subtype ↔ ec h ∈ P.map (Omega R).subtype := by
      intro h
      constructor
      · rintro ⟨p', hp', hp'eq⟩
        obtain ⟨p, hpP, rfl⟩ := Subgroup.mem_map.mp hp'
        have hpv : (om.symm p).val = h := hp'eq
        refine ⟨om (om.symm p), by rwa [MulEquiv.apply_symm_apply], ?_⟩
        show (om (om.symm p)).val = ec h
        rw [omegaCongr_val (Q := form Q 4) (R := R) (e := ec) (g := om.symm p), hpv]
      · rintro ⟨p, hpP, hpeq⟩
        refine ⟨om.symm p, ?_, ?_⟩
        · exact Subgroup.mem_map.mpr ⟨p, hpP, rfl⟩
        · show (om.symm p).val = h
          apply ec.injective
          rw [← omegaCongr_val (Q := form Q 4) (R := R) (e := ec) (g := om.symm p)]
          rw [MulEquiv.apply_symm_apply]
          exact hpeq
    have hW'fin : Module.finrank K W' = 4 := by
      have hEq : W' = W.map e.symm.toLinearMap := by
        ext x
        constructor
        · intro hx
          have hxe : e x ∈ W := hx
          exact Submodule.mem_map.mpr ⟨e x, hxe, e.symm_apply_apply x⟩
        · rintro ⟨y, hy, rfl⟩
          change e (e.symm y) ∈ W
          rwa [e.apply_symm_apply]
      rw [hEq, LinearEquiv.finrank_map_eq, h4]
    refine ⟨P', W', ?_, hW'fin, ?_, ?_, ?_, ?_⟩
    · exact hp.map om.symm.toMonoidHom
    · intro w hw
      have hwW : e w ∈ W := hw
      have h := hwtot (e w) hwW
      rwa [hform w] at h
    · intro v
      have heW_iff : v ∈ W' ↔ e v ∈ W := Iff.rfl
      constructor
      · intro hv
        have heW : e v ∈ W := heW_iff.mp hv
        refine ⟨?_, ?_⟩
        · intro g' hg'
          obtain ⟨p, hpP, rfl⟩ := Subgroup.mem_map.mp hg'
          exact (hfix_iff p v).mpr (((hwfix (e v)).mp heW).1 p hpP)
        · have h := ((hwfix (e v)).mp heW).2
          rw [← hform v]
          exact h
      · rintro ⟨hfix, hsing⟩
        have heW : e v ∈ W := by
          refine (hwfix (e v)).mpr ⟨?_, ?_⟩
          · intro p hpP
            exact (hfix_iff p v).mp (hfix (om.symm p)
              (Subgroup.mem_map.mpr ⟨p, hpP, rfl⟩))
          · rw [hform v]
            exact hsing
        exact heW_iff.mpr heW
    · apply Subgroup.ext
      intro h
      rw [hPW h]
      rw [hpfix]
      constructor
      · intro hL u hu
        have hw : e u ∈ W := hu
        have h1 : (ec h).val (e u) = e u := hL (e u) hw
        have h2 : (ec h).val (e u) = e (h.val u) := by
          rw [ec_apply]
          simp
        apply e.injective
        rw [← h2]
        exact h1
      · intro hR w hw
        have h1 : h.val (e.symm w) = e.symm w := by
          refine hR (e.symm w) ?_
          change e (e.symm w) ∈ W
          rwa [e.apply_symm_apply]
        have h2 : e (h.val (e.symm w)) = w := by
          rw [h1, e.apply_symm_apply]
        rw [ec_apply]
        exact h2
    · apply Subgroup.ext
      intro y
      constructor
      · intro hy
        obtain ⟨p', hp', rfl⟩ := Subgroup.mem_map.mp hy
        obtain ⟨p, hpP, rfl⟩ := Subgroup.mem_map.mp hp'
        have hmem : bar R p ∈ (pointGroup (form Q 3) (twoPairs_form Q 1)).map Fo.toMonoidHom := by
          rw [← hm]
          exact ⟨p, hpP, rfl⟩
        obtain ⟨c, hc, hceq⟩ := Subgroup.mem_map.mp hmem
        refine Subgroup.mem_map.mpr ⟨φ.symm c, ?_, ?_⟩
        · exact Subgroup.mem_map.mpr ⟨c, hc, rfl⟩
        · apply φ.injective
          have hL : φ (F (φ.symm c)) = Fo c := by
            rw [← conjAut_apply φ F (φ.symm c), MulEquiv.apply_symm_apply]
          have hR : φ (bar (form Q 4) (om.symm p)) = bar R p := by
            rw [orthProjectCongr_bar (Q := form Q 4) (R := R) (e := ec) (g := om.symm p)]
            rw [MulEquiv.apply_symm_apply]
          change φ (F (φ.symm c)) = φ (bar (form Q 4) (om.symm p))
          rw [hL, hR]
          exact hceq
      · intro hy
        obtain ⟨c', hc', rfl⟩ := Subgroup.mem_map.mp hy
        obtain ⟨c, hc, hceq⟩ := Subgroup.mem_map.mp hc'
        have hmem : Fo c ∈ P.map (bar R) := by
          rw [hm]
          exact ⟨c, hc, rfl⟩
        obtain ⟨p, hpP, hpeq⟩ := Subgroup.mem_map.mp hmem
        refine Subgroup.mem_map.mpr ⟨om.symm p, ?_, ?_⟩
        · exact Subgroup.mem_map.mpr ⟨p, hpP, rfl⟩
        · have hL : φ (F (φ.symm c)) = bar R p := by
            rw [← conjAut_apply φ F (φ.symm c), MulEquiv.apply_symm_apply]
            exact hpeq.symm
          have hR : φ (bar (form Q 4) (om.symm p)) = bar R p := by
            rw [orthProjectCongr_bar (Q := form Q 4) (R := R) (e := ec) (g := om.symm p)]
            rw [MulEquiv.apply_symm_apply]
          apply φ.injective
          rw [hR]
          have hsymm : (orthProjectCongr (form Q 4) (plane (form Q 3))
              (changeOrth (form Q 4) (plane (form Q 3))
                (planeEquiv (K := K) (E := E) 3)
                (fun x => planeEquiv_form Q 3 x))).symm.toMonoidHom c = φ.symm c := rfl
          rw [← hceq, hsymm]
          exact hL.symm

/-- `splitPointClass` is the transported point-translation group. -/
theorem splitPointClass_eq_splitPointGroup (Q : QuadraticForm K E) :
    splitPointClass Q = splitPointGroup Q := rfl

/-- The class stabilizer of `splitPointClass` is the semilinear-similitude image. -/
theorem splitPointClass_stabilizer_iff_similitude (Q : QuadraticForm K E)
    (ha : Q.Anisotropic) (F : MulAut (POmega Q 4)) :
    (∃ a : POmega Q 4,
      ((splitPointClass Q).map F.toMonoidHom).map (MulAut.conj a).toMonoidHom =
        splitPointClass Q) ↔
    ∃ A : SemiSim (form Q 4), simAutHom (form Q 4) A = F := by
  rw [splitPointClass_eq_splitPointGroup Q]
  exact splitPointGroup_stabilizer_iff_similitude Q ha F

/-- In `OuterAut (POmega Q 4)`, membership in `simOuter Q 4` is exactly the existence
of a representative stabilizing `splitPointClass`. -/
theorem splitPointClass_outer_stabilizer (Q : QuadraticForm K E)
    (ha : Q.Anisotropic) (F : OuterAut (POmega Q 4)) :
    (∃ F0 : MulAut (POmega Q 4),
      QuotientGroup.mk' (innerAut (POmega Q 4)) F0 = F ∧
      ∃ a : POmega Q 4,
        ((splitPointClass Q).map F0.toMonoidHom).map (MulAut.conj a).toMonoidHom =
          splitPointClass Q) ↔
    F ∈ simOuter Q 4 := by
  rw [splitPointClass_eq_splitPointGroup Q]
  exact splitPointGroup_outer_stabilizer Q ha F

#print axioms splitPointClass
#print axioms split_form_aut_or_pointwise
#print axioms splitPointClass_eq_splitPointGroup
#print axioms splitPointClass_stabilizer_iff_similitude
#print axioms splitPointClass_outer_stabilizer

end
end HS.AlmostSimple.Quadratic
