module

public import Witness.ProjectiveFull
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

def gen (i j : Fin n) (h : i≠j) (a : K) : PSL(n,K) := project n (elementary i j h a)

structure Edge (x : PSL(n,K)) (u v : V K n) : Prop where
  left : u≠0
  right : v≠0
  orth : v ⬝ᵥ u=0
  value : project n (element u v orth)=x

def Root (x : PSL(n,K)) := ∃ u v, Edge x u v

theorem zero_gen (i j : Fin n) (h : i≠j) : gen i j h (0:K)=1 := by
  have he : elementary i j h (0:K)=1 := Subtype.ext
    ((elementary_raw i j h 0).trans (Matrix.transvection_zero i j))
  rw [gen,he,map_one]

theorem gen_ne (i j : Fin n) (h : i≠j) {a : K} (ha : a≠0) : gen i j h a≠1 := by
  intro he
  obtain ⟨c,_,hc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp
    ((QuotientGroup.eq_one_iff (elementary i j h a)).mp he)
  have ht := congrArg (fun M : Mat K n => M i j) hc
  simp [Matrix.scalar_apply,elementary_raw,Matrix.transvection,Matrix.single,h] at ht
  exact ha ht.symm

theorem element_conj (g : SL(n,K)) (u v : V K n) (h : v ⬝ᵥ u=0) :
    (MulAut.conj g (element u v h)).val = T (g.val *ᵥ u) (v ᵥ* (g⁻¹).val) := by
  change g.val*T u v*(g⁻¹).val = _
  rw [T,T,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,raw_mul_inv,
      Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]

theorem lift_eq {g h : SL(n,K)} {u : V K n} (hu : u≠0)
    (hf : h.val *ᵥ u=u) (hs : (g.val-1)*(g.val-1)=0) (he : project n g=project n h) :
    g=h := by
  have hz : project n (g*h⁻¹)=1 := by rw [map_mul,map_inv,he,mul_inv_cancel]
  obtain ⟨a,_,ha⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp
    ((QuotientGroup.eq_one_iff (g*h⁻¹)).mp hz)
  have hgh : g.val = a • h.val := by
    change Matrix.scalar _ a=g.val*(h⁻¹).val at ha
    rw [Matrix.scalar_apply] at ha
    rw [Matrix.smul_eq_diagonal_mul,ha,Matrix.mul_assoc,raw_inv_mul,Matrix.mul_one]
  have hv : (g.val-1) *ᵥ u=(a-1) • u := by
    rw [Matrix.sub_mulVec,hgh,Matrix.smul_mulVec,hf,Matrix.one_mulVec,sub_smul,one_smul]
  have ho := congrArg (fun M : Mat K n => M *ᵥ u) hs
  try dsimp only at ho
  rw [←Matrix.mulVec_mulVec,hv,Matrix.mulVec_smul,hv,smul_smul,Matrix.zero_mulVec] at ho
  have h1 := sub_eq_zero.mp (mul_self_eq_zero.mp ((smul_eq_zero.mp ho).resolve_right hu))
  exact Subtype.ext (by rwa [h1,one_smul] at hgh)

theorem element_sq (u v : V K n) (h : v ⬝ᵥ u=0) :
    ((element u v h).val-1)*((element u v h).val-1)=0 := by
  change (T u v-1)*(T u v-1)=0
  simp [T,vecMulVec_mul_vecMulVec,h]

theorem comm_lift (g : SL(n,K)) (u v : V K n) (h : v ⬝ᵥ u=0) (hu : u≠0)
    (he : Commute (project n g) (project n (element u v h))) :
    Commute g (element u v h) := by
  have hq : project n (MulAut.conj g (element u v h))=project n (element u v h) := by
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,he.eq,mul_inv_cancel_right]
  have hs : (v ᵥ* (g⁻¹).val) ⬝ᵥ (g.val *ᵥ u)=0 := by
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,raw_inv_mul,Matrix.vecMul_one,h]
  have he' : MulAut.conj g (element u v h)=element _ _ hs :=
    Subtype.ext (element_conj g u v h)
  have heq := lift_eq hu (show (element u v h).val *ᵥ u=u by
    rw [mulVec_element,h,zero_smul,add_zero])
    (g:=MulAut.conj g (element u v h)) (by rw [he']; exact element_sq _ _ hs) hq
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at heq
  exact heq

#print axioms lift_eq
#print axioms comm_lift

end HS.AlmostSimple.FieldGeometry
