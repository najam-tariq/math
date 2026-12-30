module

public import Witness.BinaryRankOneGroup
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

@[expose] public section

open Matrix
open scoped MatrixGroups Pointwise BigOperators

namespace HS.AlmostSimple.BinaryRankOne

variable {n : ℕ}

def Points (n : ℕ) := {v : V n // v ≠ 0}

instance : MulAction (BinarySL n) (Points n) where
  smul g v := ⟨SpecialLinearGroup.toLin' g v.1,
    (SpecialLinearGroup.toLin' g).map_ne_zero_iff.mpr v.2⟩
  one_smul v := Subtype.ext (congrFun
    (congrArg (fun f : V n ≃ₗ[K] V n => (f : V n → V n))
      (map_one (SpecialLinearGroup.toLin' (n := Fin n) (R := K)))) v.1)
  mul_smul g h v := Subtype.ext (congrFun
    (congrArg (fun f : V n ≃ₗ[K] V n => (f : V n → V n))
      (map_mul SpecialLinearGroup.toLin' g h)) v.1)

theorem smul_val (g : BinarySL n) (p : Points n) : (g • p).val = g.val *ᵥ p.val := rfl

private theorem self_add_vector (x : V n) : x+x=0 :=
  funext fun i => binary_add_self (x i)

private theorem bits (a : K) : a=0 ∨ a=1 := (by decide : ∀ z : K, z=0 ∨ z=1) a

private theorem functional_dot (f : Module.Dual K (V n)) :
    ∃ v : V n, ∀ x : V n, v ⬝ᵥ x = f x := by
  let b := Pi.basisFun K (Fin n)
  let v : V n := fun i => f (b i)
  refine ⟨v,fun x => ?_⟩
  have h := congrArg f (b.sum_repr x)
  simpa [v,b,dotProduct,map_sum,map_smul,smul_eq_mul,mul_comm] using h

/-- A binary transvection can move one nonzero vector to another while
fixing a specified vector distinct from both. -/
theorem move_vector_fix (p x y : V n) (hx : x≠0) (hy : y≠0)
    (hxp : x≠p) (hyp : y≠p) :
    ∃ g : BinarySL n, g.val *ᵥ p = p ∧ g.val *ᵥ x = y := by
  by_cases hxy : x=y
  · exact ⟨1,Matrix.one_mulVec p,(Matrix.one_mulVec x).trans hxy⟩
  let u := x+y
  let W := Submodule.span K ({p,u} : Set (V n))
  have hspan : x∉W := by
    intro h
    obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp h
    rcases bits a with ha | ha <;> rcases bits b with hb | hb
    · exact hx (by simpa [ha,hb] using he.symm)
    · have hh : x+y=x+0 := by simpa [ha,hb,u] using he
      exact hy (add_left_cancel hh)
    · exact hxp (by simpa [ha,hb] using he.symm)
    · have hh : p+(x+y)=x := by simpa [ha,hb,u] using he
      have hpy : p+y=0 := by
        apply add_right_cancel (b:=x)
        calc (p+y)+x = p+(x+y) := by abel
             _ = x := hh
             _ = 0+x := by simp
      have heq : p=y := by
        apply add_right_cancel (b:=y)
        rw [hpy,self_add_vector]
      exact hyp heq.symm
  obtain ⟨f,hfx,hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hspan inferInstance
  have hon (w : V n) (hw : w∈W) : f w=0 := by
    have z : f w ∈ W.map f := ⟨w,hw,rfl⟩
    rw [hmap] at z
    exact z
  have hfp : f p=0 := hon p (Submodule.subset_span (by simp))
  have hfu : f u=0 := hon u (Submodule.subset_span (by simp))
  have hfx' := (bits (f x)).resolve_left hfx
  obtain ⟨v,hv⟩ := functional_dot f
  let h := (hv u).trans hfu
  refine ⟨element u v h,?_,?_⟩
  · rw [mulVec_element,hv,hfp,zero_smul,add_zero]
  · rw [mulVec_element,hv,hfx',one_smul,show u=x+y from rfl,← add_assoc,self_add_vector,zero_add]

theorem binary_two_pretransitive (n : ℕ) : MulAction.IsMultiplyPretransitive (BinarySL n) (Points n) 2 := by
  apply MulAction.is_two_pretransitive_iff.mpr
  intro a b c d hab hcd
  obtain ⟨g,_,hg⟩ := move_vector_fix (0:V n) a.val c.val a.property c.property a.property c.property
  have hga : g • a=c := Subtype.ext hg
  have hbc : g • b ≠ c := by
    rw [← hga]
    intro he
    exact hab ((MulAction.injective g he).symm)
  obtain ⟨t,htc,htb⟩ := move_vector_fix c.val (g • b).val d.val (g • b).property d.property
    (fun h => hbc (Subtype.ext h)) (fun h => hcd (Subtype.ext h).symm)
  refine ⟨t*g,?_,?_⟩
  · rw [SemigroupAction.mul_smul,hga]
    exact Subtype.ext htc
  · rw [SemigroupAction.mul_smul]
    exact Subtype.ext htb

theorem binary_faithful (n : ℕ) : FaithfulSMul (BinarySL n) (Points n) := by
  constructor
  intro g h heq
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  let p : Points n := ⟨Pi.single i 1,by intro he; have hh := congrFun he i; simp at hh⟩
  exact congrArg (fun x : Points n => x.val) (heq p)

def binary_iwasawa (n : ℕ) : MulAction.IwasawaStructure (BinarySL n) (Points n) where
  T p := rootGroup p.val
  is_comm p := ⟨⟨fun x y => Subtype.ext (rootGroup_commute p.val x.property y.property).eq⟩⟩
  is_conj g p := by
    rw [Subgroup.pointwise_smul_def]
    apply le_antisymm
    · intro x hx
      let y := MulAut.conj g⁻¹ x
      have hy := conj_root_mem g⁻¹ hx
      have he : (g⁻¹).val *ᵥ (g • p).val = p.val := by
        rw [smul_val,Matrix.mulVec_mulVec,raw_inv_mul,Matrix.one_mulVec]
      rw [he] at hy
      exact Subgroup.mem_map.mpr ⟨y,hy,by simp [y,MulAut.conj_apply,mul_assoc]⟩
    · rintro x ⟨y,hy,rfl⟩
      exact conj_root_mem g hy
  is_generator := by
    apply binarySl_eq_top_of_transvections
    rintro ⟨i,j,hij,c⟩
    rcases bits c with hc | hc
    · subst c
      have hz : binaryTransvection ⟨i,j,hij,0⟩=1 :=
        Subtype.ext (Matrix.transvection_zero i j)
      rw [hz]
      exact Subgroup.one_mem _
    · subst c
      let u : Points n := ⟨Pi.single i 1,by intro h; have he := congrFun h i; simp at he⟩
      apply le_iSup (fun p : Points n => rootGroup p.val) u
      rw [← element_basis i j hij]
      exact ⟨Pi.single j 1,by rw [dotProduct_single_one]; simp [hij],rfl⟩

#print axioms binary_two_pretransitive
#print axioms binary_faithful
#print axioms binary_iwasawa
end HS.AlmostSimple.BinaryRankOne
