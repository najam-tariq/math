module

public import Witness.ProjectiveFourThreeGeneration

@[expose] public section

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization Pointwise

namespace HS.AlmostSimple.TernaryRankOne

variable {n : ℕ}

private theorem root_scale_le (u : V n) (a : K) : rootGroup (a • u) ≤ rootGroup u := by
  intro g hg
  obtain ⟨v,hv,hg⟩ := hg
  refine ⟨a • v,?_,?_⟩
  · rw [smul_dotProduct]
    rwa [dotProduct_smul] at hv
  · rw [hg,T,T,smul_vecMulVec,vecMulVec_smul]

private theorem root_scale_eq (u : V n) {a : K} (ha : a≠0) :
    rootGroup (a • u)=rootGroup u := by
  apply le_antisymm (root_scale_le u a)
  have h := root_scale_le (a • u) a⁻¹
  rwa [smul_smul,inv_mul_cancel₀ ha,one_smul] at h

def projectiveRoot (p : Points n) : Subgroup (PSL(n,K)) :=
  Projectivization.lift (fun u => (rootGroup u.val).map (project n))
    (by
      intro a b c h
      have hc : c≠0 := by
        intro e
        apply a.property
        rw [e,zero_smul] at h
        exact h
      change (rootGroup a.val).map (project n)=(rootGroup b.val).map (project n)
      rw [show a.val=c • b.val from h,root_scale_eq _ hc]) p

theorem projective_root_mk (u : V n) (hu : u≠0) :
    projectiveRoot (Projectivization.mk K u hu) = (rootGroup u).map (project n) := rfl

private theorem raw_conj (g : SL(n,K)) (u : V n) :
    (rootGroup u).map (MulAut.conj g).toMonoidHom = rootGroup (g.val *ᵥ u) := by
  apply le_antisymm
  · rintro x ⟨h,hh,rfl⟩
    exact conj_root_mem g hh
  · intro x hx
    let y := MulAut.conj g⁻¹ x
    have hy := conj_root_mem g⁻¹ hx
    rw [Matrix.mulVec_mulVec,raw_inv_mul,Matrix.one_mulVec] at hy
    exact ⟨y,hy,by simp [y,MulAut.conj_apply,mul_assoc]⟩

theorem projective_root_conj (g : PSL(n,K)) (u : Points n) :
    projectiveRoot (g • u)=MulAut.conj g • projectiveRoot u := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(n,K))) g
  induction u using Projectivization.ind with
  | h u hu =>
    change projectiveRoot (project n g • Projectivization.mk K u hu) =
      MulAut.conj (project n g) • projectiveRoot (Projectivization.mk K u hu)
    erw [project_smul_mk,projective_root_mk,projective_root_mk,Subgroup.pointwise_smul_def]
    erw [← raw_conj,Subgroup.map_map,Subgroup.map_map]
    congr 1

theorem projective_root_commute (u : Points n) : IsMulCommutative (projectiveRoot u) := by
  induction u using Projectivization.ind with
  | h u hu =>
    rw [projective_root_mk]
    refine ⟨⟨?_⟩⟩
    intro a b
    obtain ⟨x,hx,ha⟩ := a.property
    obtain ⟨y,hy,hb⟩ := b.property
    apply Subtype.ext
    change a.val*b.val=b.val*a.val
    rw [←ha,←hb,←map_mul,←map_mul,(rootGroup_commute u hx hy).eq]

def projectiveFourIwasawa : MulAction.IwasawaStructure (PSL(4,K)) (Points 4) where
  T := projectiveRoot
  is_comm := projective_root_commute
  is_conj := projective_root_conj
  is_generator := by
    let H := iSup (projectiveRoot (n:=4))
    have hH : H.comap (project 4)=⊤ := by
      apply eq_top_of_elementary
      intro i j hij a
      let v : V 4 := Pi.single i 1
      have hn : v ≠ 0 := by
        intro hh
        have he := congrFun hh i
        simp [v] at he
      let x := Projectivization.mk K v hn
      change project 4 (elementary i j hij a)∈H
      apply le_iSup (projectiveRoot (n:=4)) x
      rw [show x=Projectivization.mk K v hn from rfl,projective_root_mk]
      exact ⟨_,⟨Pi.single j a,by rw [dotProduct_single_one]; simp [hij],rfl⟩,rfl⟩
    apply top_unique
    intro g _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center Four) g
    change x∈H.comap (project 4)
    rw [hH]
    exact Subgroup.mem_top _

theorem pslFourThree_isSimpleGroup : IsSimpleGroup (PSL(4,K)) := by
  letI := projective_four_nontrivial
  letI := MulAction.isPreprimitive_of_is_two_pretransitive (projective_two_pretransitive 4)
  exact projectiveFourIwasawa.isSimpleGroup projective_four_perfect (faithful_projective 4)

#print axioms projective_root_conj
#print axioms projective_root_commute
#print axioms pslFourThree_isSimpleGroup
end HS.AlmostSimple.TernaryRankOne
