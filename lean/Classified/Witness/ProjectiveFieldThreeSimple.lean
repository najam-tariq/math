module

public import Witness.ProjectiveFieldThreeGeneration

@[expose] public section

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization Pointwise commutatorElement

namespace HS.AlmostSimple.FieldRankOne

variable {K : Type*} [Field K]

variable {n : ℕ}

theorem field_third (hn : 3≤n) (i j : Fin n) : ∃ k : Fin n, i≠k ∧ k≠j := by
  let s := ({i,j} : Finset (Fin n))
  have hcard : s.card≤2 := (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card<(Finset.univ : Finset (Fin n)).card by simp; omega)
  simp only [s,Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  exact ⟨k,Ne.symm hk.1,hk.2⟩

private theorem commutator_transvection (i j k : Fin n)
    (hij : i≠j) (hik : i≠k) (hkj : k≠j) (r : K) :
    ⁅elementary i k hik (1:K),elementary k j hkj r⁆=elementary i j hij r := by
  let a := elementary i k hik (1:K)
  let b := elementary k j hkj r
  let c := elementary i j hij r
  let X : Mat K n := single i k 1
  let Y : Mat K n := single k j r
  let Z : Mat K n := single i j r
  have hXY : X*Y=Z := by simp [X,Y,Z,Matrix.single_mul_single_same]
  have hYX : Y*X=0 := by dsimp [Y,X]; rw [Matrix.single_mul_single_of_ne (h := hij.symm)]
  have hZY : Z*Y=0 := by dsimp [Z,Y]; rw [Matrix.single_mul_single_of_ne (h := hkj.symm)]
  have hZX : Z*X=0 := by dsimp [Z,X]; rw [Matrix.single_mul_single_of_ne (h := hij.symm)]
  have hP : a*b=c*(b*a) := by
    apply Subtype.ext
    change a.val*b.val=c.val*(b.val*a.val)
    change (elementary i k hik (1:K)).val*(elementary k j hkj r).val =
      (elementary i j hij r).val*((elementary k j hkj r).val*(elementary i k hik (1:K)).val)
    rw [show (elementary i k hik (1:K)).val=1+X from element_basis i k hik 1,
      show (elementary k j hkj r).val=1+Y from element_basis k j hkj r,
      show (elementary i j hij r).val=1+Z from element_basis i j hij r]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,hXY,hYX,hZY,hZX,add_zero]
    abel
  change ⁅a,b⁆=c
  calc
    _ = a*b*(b*a)⁻¹ := by rw [commutatorElement_def,_root_.mul_inv_rev,mul_assoc]
    _ = c := by rw [hP,mul_inv_cancel_right]

theorem projective_field_perfect : commutator (PSL(n+3,K))=⊤ := by
  let N := (commutator (PSL(n+3,K))).comap (project (K:=K) (n+3))
  have hN : N=⊤ := by
    apply eq_top_of_elementary
    intro i j hij a
    obtain ⟨k,hik,hkj⟩ := field_third (by omega) i j
    change project (K:=K) (n+3) (elementary i j hij a) ∈ commutator (PSL(n+3,K))
    rw [← commutator_transvection i j k hij hik hkj a,map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  apply top_unique
  intro x _
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(n+3,K))) x
  change g∈N
  rw [hN]
  exact Subgroup.mem_top g

theorem projective_field_nontrivial : Nontrivial (PSL(n+3,K)) := by
  have h01 : (0 : Fin (n+3))≠1 := by
    intro h
    simpa using congrArg Fin.val h
  let t := elementary 0 1 h01 (1:K)
  refine ⟨project (K:=K) (n+3) t,1,?_⟩
  intro h
  have hZ := (QuotientGroup.eq_one_iff t).mp h
  obtain ⟨a,_,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hZ
  have h' := congrArg (fun M : Mat K (n+3) => M 0 1) he
  change (Matrix.scalar (Fin (n+3)) a) 0 1=t.val 0 1 at h'
  have ht : t.val 0 1=1 := by
    change (elementary 0 1 h01 (1:K)).val 0 1=1
    have hh : (elementary 0 1 h01 (1:K)).val=Matrix.transvection 0 1 (1:K) :=
      element_basis (K:=K) (n:=n+3) 0 1 h01 1
    rw [hh]
    simp [Matrix.transvection,Matrix.single,h01]
  simp [Matrix.scalar_apply,ht,h01] at h'

private theorem root_scale_le (u : V K n) (a : K) : rootGroup (a • u) ≤ rootGroup u := by
  intro g hg
  obtain ⟨v,hv,hg⟩ := hg
  refine ⟨a • v,?_,?_⟩
  · rw [smul_dotProduct]
    rwa [dotProduct_smul] at hv
  · rw [hg,T,T,smul_vecMulVec,vecMulVec_smul]

private theorem root_scale_eq (u : V K n) {a : K} (ha : a≠0) :
    rootGroup (a • u)=rootGroup u := by
  apply le_antisymm (root_scale_le u a)
  have h := root_scale_le (a • u) a⁻¹
  rwa [smul_smul,inv_mul_cancel₀ ha,one_smul] at h

def projectiveRoot (p : Points K n) : Subgroup (PSL(n,K)) :=
  Projectivization.lift (fun u => (rootGroup u.val).map (project (K:=K) n))
    (by
      intro a b c h
      have hc : c≠0 := by
        intro e
        apply a.property
        rw [e,zero_smul] at h
        exact h
      change (rootGroup a.val).map (project (K:=K) n)=(rootGroup b.val).map (project (K:=K) n)
      rw [show a.val=c • b.val from h,root_scale_eq _ hc]) p

theorem projective_root_mk (u : V K n) (hu : u≠0) :
    projectiveRoot (Projectivization.mk K u hu) = (rootGroup u).map (project (K:=K) n) := rfl

private theorem raw_conj (g : SL(n,K)) (u : V K n) :
    (rootGroup u).map (MulAut.conj g).toMonoidHom = rootGroup (g.val *ᵥ u) := by
  apply le_antisymm
  · rintro x ⟨h,hh,rfl⟩
    exact conj_root_mem g hh
  · intro x hx
    let y := MulAut.conj g⁻¹ x
    have hy := conj_root_mem g⁻¹ hx
    rw [Matrix.mulVec_mulVec,raw_inv_mul,Matrix.one_mulVec] at hy
    exact ⟨y,hy,by simp [y,MulAut.conj_apply,mul_assoc]⟩

theorem projective_root_conj (g : PSL(n,K)) (u : Points K n) :
    projectiveRoot (g • u)=MulAut.conj g • projectiveRoot u := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(n,K))) g
  induction u using Projectivization.ind with
  | h u hu =>
    change projectiveRoot (project (K:=K) n g • Projectivization.mk K u hu) =
      MulAut.conj (project (K:=K) n g) • projectiveRoot (Projectivization.mk K u hu)
    erw [project_smul_mk,projective_root_mk,projective_root_mk,Subgroup.pointwise_smul_def]
    erw [← raw_conj,Subgroup.map_map,Subgroup.map_map]
    congr 1

theorem projective_root_commute (u : Points K n) : IsMulCommutative (projectiveRoot u) := by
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

def projectiveIwasawa : MulAction.IwasawaStructure (PSL(n+3,K)) (Points K (n+3)) where
  T := projectiveRoot
  is_comm := projective_root_commute
  is_conj := projective_root_conj
  is_generator := by
    let H := iSup (projectiveRoot (n:=n+3) (K:=K))
    have hH : H.comap (project (K:=K) (n+3))=⊤ := by
      apply eq_top_of_elementary
      intro i j hij a
      let v : V K (n+3) := Pi.single i 1
      have hn : v ≠ 0 := by
        intro hh
        have he := congrFun hh i
        simp [v] at he
      let x := Projectivization.mk K v hn
      change project (K:=K) (n+3) (elementary i j hij a)∈H
      apply le_iSup (projectiveRoot (n:=n+3) (K:=K)) x
      rw [show x=Projectivization.mk K v hn from rfl,projective_root_mk]
      exact ⟨_,⟨Pi.single j a,by rw [dotProduct_single_one]; simp [hij],rfl⟩,rfl⟩
    apply top_unique
    intro g _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(n+3,K))) g
    change x∈H.comap (project (K:=K) (n+3))
    rw [hH]
    exact Subgroup.mem_top _


theorem projective_field_isSimpleGroup (hn : 3≤n) : IsSimpleGroup (PSL(n,K)) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
  letI := projective_field_nontrivial (K:=K) (n:=m)
  letI := MulAction.isPreprimitive_of_is_two_pretransitive (projective_two_pretransitive (K:=K) (m+3))
  exact projectiveIwasawa.isSimpleGroup (projective_field_perfect (K:=K) (n:=m))
    (faithful_projective (K:=K) (m+3))

theorem projective_three_nontrivial : Nontrivial (PSL(3,K)) :=
  projective_field_nontrivial (n:=0)

abbrev projectiveThreeIwasawa : MulAction.IwasawaStructure (PSL(3,K)) (Points K 3) :=
  projectiveIwasawa (n:=0)

theorem projective_three_perfect : commutator (PSL(3,K))=⊤ :=
  projective_field_perfect (n:=0)

theorem projective_field_three_isSimpleGroup : IsSimpleGroup (PSL(3,K)) :=
  projective_field_isSimpleGroup (by decide)

#print axioms projective_field_perfect
#print axioms projective_field_isSimpleGroup
#print axioms projective_root_conj
#print axioms projective_three_perfect
#print axioms projective_field_three_isSimpleGroup
end HS.AlmostSimple.FieldRankOne
