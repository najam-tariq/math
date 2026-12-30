import NT.AlgebraicGeometry.CechCohomology.BoxBasis
import NT.AlgebraicGeometry.CechCohomology.AngularCaps

open Set Topology
open scoped Classical

namespace SerreFAC.Block
noncomputable section

def polarPut (q : ↥PolarRange) : Cylinder := (polarCylinder.symm q).val

theorem polarPut_embedding : IsEmbedding polarPut :=
  IsEmbedding.subtypeVal.comp polarCylinder.symm.isEmbedding

theorem polarPut_range : range polarPut = {p : Cylinder | p.val.1≠(0:Plane)} := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact (polarCylinder.symm q).property
  · intro h
    exact ⟨polarCylinder ⟨p,h⟩,congrArg Subtype.val (polarCylinder.symm_apply_apply ⟨p,h⟩)⟩

theorem polarPut_norm (q : ↥PolarRange) : ‖(polarPut q).val.1‖=q.val.1.1.val :=
  scale_norm q.val.1.1 q.val.1.2

theorem polarPut_height (q : ↥PolarRange) : (polarPut q).val.2=q.val.2 := rfl

theorem polarPut_mem_polarBox (q : ↥PolarRange) (r s : ℝ) (a : Direction) (ε l h : ℝ) :
    polarPut q∈polarBox r s a ε l h ↔ q.val∈polarProduct r s a ε l h := by
  constructor
  · rintro ⟨p,hp,he⟩
    have hh : p=polarCylinder.symm q := Subtype.ext he
    subst p
    change (polarCylinder (polarCylinder.symm q)).val∈polarProduct r s a ε l h at hp
    simpa only [Homeomorph.apply_symm_apply] using hp
  · intro hq
    refine ⟨polarCylinder.symm q,?_,rfl⟩
    change (polarCylinder (polarCylinder.symm q)).val∈polarProduct r s a ε l h
    simpa only [Homeomorph.apply_symm_apply] using hq

structure PolarTrace (S : Set Cylinder) where
  R : Set ℝ
  Z : Set ℝ
  K : Set Cap
  radialConvex : Convex ℝ R
  heightConvex : Convex ℝ Z
  traces : ∀ q : ↥PolarRange, polarPut q∈S ↔
    q.val.1.1.val∈R ∧ q.val.2∈Z ∧ q.val.1.2∈capMeet K

def PolarTrace.inter {S T : Set Cylinder} (a : PolarTrace S) (b : PolarTrace T) :
    PolarTrace (S∩T) where
  R := a.R∩b.R
  Z := a.Z∩b.Z
  K := a.K∪b.K
  radialConvex := a.radialConvex.inter b.radialConvex
  heightConvex := a.heightConvex.inter b.heightConvex
  traces := fun q => by simp only [mem_inter_iff,a.traces,b.traces,capMeet_inter]; tauto

def univ_trace : PolarTrace (univ : Set Cylinder) where
  R := univ
  Z := univ
  K := ∅
  radialConvex := convex_univ
  heightConvex := convex_univ
  traces := by simp [capMeet_univ]

def centered_trace (d l h : ℝ) : PolarTrace (centeredBox d l h) where
  R := Iio d
  Z := Ioo l h
  K := ∅
  radialConvex := convex_Iio _
  heightConvex := convex_Ioo _ _
  traces := by
    intro q
    change ‖(polarPut q).val.1‖ < d ∧ (polarPut q).val.2∈Ioo l h ↔ _
    simp [polarPut_norm,polarPut_height,capMeet_univ]

def radial_trace (r s : ℝ) (a : Direction) (ε l h : ℝ) (h₀ : 0<ε) (h₁ : ε<1) :
    PolarTrace (polarBox r s a ε l h) where
  R := Ioo r s
  Z := Ioo l h
  K := {⟨a,ε,h₀,h₁⟩}
  radialConvex := convex_Ioo _ _
  heightConvex := convex_Ioo _ _
  traces := fun q => by
    rw [polarPut_mem_polarBox]
    simp only [polarProduct,mem_prod,mem_preimage,capMeet_singleton]
    tauto

def groupInter (F : Finset (Set Cylinder)) : Set Cylinder := {p | ∀ S∈F, p∈S}

theorem groupInter_insert (S : Set Cylinder) (F : Finset (Set Cylinder)) :
    groupInter (insert S F)=S∩groupInter F := by
  ext x
  simp [groupInter,Finset.mem_insert,or_imp,forall_and]

theorem groupInter_empty : groupInter ∅=univ := by ext x; simp [groupInter]

theorem trace_all (F : Finset (Set Cylinder)) (hF : ∀ S∈F, Box S) :
    Nonempty (PolarTrace (groupInter F)) := by
  induction F using Finset.induction_on with
  | empty =>
    rw [groupInter_empty]
    exact ⟨univ_trace⟩
  | insert S F hs ih =>
    have hS := hF S (Finset.mem_insert_self _ _)
    obtain ⟨rest⟩ := ih (fun T hT => hF T (Finset.mem_insert_of_mem hT))
    rw [groupInter_insert]
    cases hS with
    | center d l h h₀ h₁ => exact ⟨(centered_trace d l h).inter rest⟩
    | radial r s a ε l h h₀ h₁ => exact ⟨(radial_trace r s a ε l h h₀ h₁).inter rest⟩

def HasRadial (F : Finset (Set Cylinder)) : Prop :=
  ∃ r s a ε l h, 0<ε ∧ ε<1 ∧ polarBox r s a ε l h∈F

theorem trace_punctured (F : Finset (Set Cylinder)) (hF : ∀ S∈F, Box S) (hP : HasRadial F) :
    ∃ trace : PolarTrace (groupInter F), trace.K.Nonempty ∧ groupInter F⊆range polarPut := by
  obtain ⟨r,s,a,ε,l,h,h₀,h₁,hmem⟩ := hP
  obtain ⟨base⟩ := trace_all F hF
  have eq : groupInter F ∩ polarBox r s a ε l h = groupInter F :=
    inter_eq_left.mpr (fun x hx => hx _ hmem)
  have hsub : groupInter F⊆range polarPut := by
    intro x hx
    obtain ⟨p,hp,he⟩ := hx _ hmem
    exact ⟨polarCylinder p,(congrArg Subtype.val (polarCylinder.symm_apply_apply p)).trans he⟩
  let b := base.inter (radial_trace r s a ε l h h₀ h₁)
  let tr : PolarTrace (groupInter F) :=
    ⟨b.R,b.Z,b.K,b.radialConvex,b.heightConvex,fun q => (Iff.of_eq (congrArg (fun S : Set Cylinder => polarPut q∈S) eq.symm)).trans (b.traces q)⟩
  exact ⟨tr,⟨⟨a,ε,h₀,h₁⟩,Or.inr rfl⟩,hsub⟩

def centerAmbient (d l h : ℝ) : Set (Plane×ℝ) :=
  Metric.ball 0 d ×ˢ Ioo l h

theorem centerAmbient_convex (d l h : ℝ) : Convex ℝ (centerAmbient d l h) :=
  (convex_ball _ _).prod (convex_Ioo _ _)

theorem center_preimage (d l h : ℝ) :
    centeredBox d l h = Subtype.val ⁻¹' centerAmbient d l h := by
  ext x
  simp [centeredBox,centerAmbient,Metric.mem_ball,dist_zero_right]

theorem all_center_repr (F : Finset (Set Cylinder))
    (hF : ∀ S∈F, Box S) (hP : ¬ HasRadial F) :
    ∃ T : Set (Plane×ℝ), Convex ℝ T ∧ groupInter F=Subtype.val ⁻¹' T := by
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨univ,convex_univ,by rw [groupInter_empty,preimage_univ]⟩
  | insert S F hs ih =>
    obtain ⟨T,hT,he⟩ := ih (fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ)) (by
      rintro ⟨r,s,a,ε,l,h,h₀,h₁,hP'⟩
      exact hP ⟨r,s,a,ε,l,h,h₀,h₁,Finset.mem_insert_of_mem hP'⟩)
    cases hF _ (Finset.mem_insert_self S F) with
    | center d l h h₀ h₁ =>
      exact ⟨centerAmbient d l h∩T,(centerAmbient_convex _ _ _).inter hT,by
        rw [groupInter_insert,center_preimage,he,preimage_inter]⟩
    | radial r s a ε l h h₀ h₁ =>
      exact (hP ⟨r,s,a,ε,l,h,h₀,h₁,Finset.mem_insert_self _ _⟩).elim

#print axioms trace_punctured
#print axioms all_center_repr

end
end SerreFAC.Block
