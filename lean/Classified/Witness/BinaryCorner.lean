module

public import Witness.BinaryUpperCentralizer

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise
namespace HS.AlmostSimple.BinaryGeometry

open BinaryRankOne
variable {n : ℕ}

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- It is enough to embed the triangular group in a Sylow subgroup:
the latter's center is nontrivial and lies in the former's centralizer. -/
theorem corner_image (hn : 3≤n) (f : MulAut (BinarySL n)) :
    ∃ g : BinarySL n, f (corner hn)=MulAut.conj g (corner hn) := by
  obtain ⟨P,hP⟩ := (upper_two_group n).exists_le_sylow
  have ht : corner hn∈P := hP (gen_upper _ _ (ends hn))
  haveI : Nontrivial P := ⟨⟨⟨corner hn,ht⟩,1,
    fun h => gen_ne_one _ _ (ends hn).ne (congrArg Subtype.val h)⟩⟩
  haveI := P.isPGroup'.center_nontrivial
  obtain ⟨z,hz⟩ := exists_ne (1:Subgroup.center P)
  have hne : z.val.val≠1 := fun h => hz (Subtype.ext (Subtype.ext h))
  have hc (x : BinarySL n) (hx : x∈P) : x*z.val.val=z.val.val*x :=
    congrArg (fun y : P => y.val) ((Subgroup.mem_center_iff.mp z.property) ⟨x,hx⟩)
  have he : z.val.val=corner hn :=
    (central_cases hn _ (fun u hu => hc u (hP hu))).resolve_left hne
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (BinarySL n) P (f • P)
  let k : MulAut (BinarySL n) := MulAut.conj g⁻¹ * f
  have hk : k • P=P := by
    dsimp only [k]
    rw [SemigroupAction.mul_smul,←hg,Sylow.smul_def,←SemigroupAction.mul_smul,
      ←map_mul,inv_mul_cancel,map_one,one_smul]
  have hm : P.toSubgroup.map k.toMonoidHom=P.toSubgroup := by
    have hh := congrArg (fun S : Sylow 2 (BinarySL n) => S.toSubgroup) hk
    change (k • P : Sylow 2 (BinarySL n)).toSubgroup=P.toSubgroup at hh
    rw [Sylow.pointwise_smul_def,Subgroup.pointwise_smul_def] at hh
    exact hh
  have hc' (u : BinarySL n) (hu : u∈upper n) : u*k z.val.val=k z.val.val*u := by
    have hi : u∈P.toSubgroup.map k.toMonoidHom := hm.symm ▸ hP hu
    obtain ⟨x,hx,hxu⟩ := Subgroup.mem_map.mp hi
    change k x=u at hxu
    rw [←hxu,←map_mul,←map_mul,hc x hx]
  have he' := (central_cases hn _ hc').resolve_left
    (fun h => hne (k.injective (h.trans (map_one k).symm)))
  rw [he] at he'
  refine ⟨g,?_⟩
  simpa [k,MulAut.mul_apply,MulAut.conj_apply,mul_assoc] using congrArg (MulAut.conj g) he'

def IsRoot (x : BinarySL n) : Prop :=
  ∃ u v : V n, u≠0 ∧ v≠0 ∧ v ⬝ᵥ u=0 ∧ x.val=T u v

theorem corner_rank (hn : 3≤n) (f : MulAut (BinarySL n)) : IsRoot (f (corner hn)) := by
  obtain ⟨g,hg⟩ := corner_image hn f
  let a : V n := Pi.single (lo hn) 1
  let b : V n := Pi.single (hi hn) 1
  refine ⟨g.val *ᵥ a,b ᵥ* (g⁻¹).val,?_,?_,?_,?_⟩
  · intro hz
    have he := congrArg (fun v => (g⁻¹).val *ᵥ v) hz
    try dsimp only at he
    rw [Matrix.mulVec_mulVec,raw_inv_mul,Matrix.one_mulVec,Matrix.mulVec_zero] at he
    have hh := congrFun he (lo hn)
    simp [a] at hh
  · intro hz
    have he := congrArg (fun v => v ᵥ* g.val) hz
    try dsimp only at he
    rw [Matrix.vecMul_vecMul,raw_inv_mul,Matrix.vecMul_one,Matrix.zero_vecMul] at he
    have hh := congrFun he (hi hn)
    simp [b] at hh
  · rw [Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,raw_inv_mul,Matrix.vecMul_one]
    simp [a,b,(ends hn).ne]
  · rw [hg]
    change g.val*(1+single (lo hn) (hi hn) 1)*(g⁻¹).val = _
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,raw_mul_inv,
      Matrix.single_eq_single_vecMulVec_single,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
    rfl

#print axioms corner_image
#print axioms corner_rank

end HS.AlmostSimple.BinaryGeometry
