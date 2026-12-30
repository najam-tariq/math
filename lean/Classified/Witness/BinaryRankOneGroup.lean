module

public import Witness.ProjectiveBinaryRank
public import Mathlib.GroupTheory.GroupAction.Iwasawa

@[expose] public section

open Matrix
open scoped MatrixGroups Pointwise

namespace HS.AlmostSimple.BinaryRankOne

abbrev K := ZMod 2
abbrev V (n : ℕ) := Fin n → K
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) K

variable {n : ℕ}

def T (u v : V n) : Mat n := 1 + vecMulVec u v

theorem binaryTwoZero : (2 : K) = 0 := by decide

theorem binary_add_self (a : K) : a+a=0 := by
  rw [← two_mul,binaryTwoZero,zero_mul]

private theorem vec_add (u x y : V n) :
    vecMulVec u (x+y) = vecMulVec u x + vecMulVec u y := by
  ext i j
  simp [vecMulVec_apply,mul_add]

theorem T_mul (u v w : V n) (h : v ⬝ᵥ u = 0) :
    T u v * T u w = T u (v+w) := by
  simp only [T,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,vecMulVec_mul_vecMulVec,
    h,zero_smul,vecMulVec_zero,add_zero,vec_add,add_assoc]

theorem T_sq (u v : V n) (h : v ⬝ᵥ u = 0) : T u v * T u v = 1 := by
  rw [T_mul u v v h,show v+v=0 from funext fun i => binary_add_self (v i)]
  simp [T]

def element (u v : V n) (h : v ⬝ᵥ u = 0) : BinarySL n :=
  ⟨T u v,by
    have he := congrArg Matrix.det (T_sq u v h)
    rw [Matrix.det_mul,Matrix.det_one] at he
    exact (by decide : ∀ z : K, z*z=1 → z=1) _ he⟩

theorem element_basis (i j : Fin n) (h : i≠j) :
    element (Pi.single i 1) (Pi.single j 1) (by rw [dotProduct_single_one]; simp [h]) =
      binaryTransvection ⟨i,j,h,1⟩ := by
  apply Subtype.ext
  change 1+vecMulVec (Pi.single i 1) (Pi.single j 1)=1+single i j 1
  rw [Matrix.single_eq_single_vecMulVec_single]

theorem mulVec_element (u v x : V n) (h : v ⬝ᵥ u = 0) :
    (element u v h).val *ᵥ x = x + (v ⬝ᵥ x) • u := by
  change (1+vecMulVec u v) *ᵥ x = _
  rw [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.vecMulVec_mulVec]
  congr 1
  ext i
  exact mul_comm _ _

def rootGroup (u : V n) : Subgroup (BinarySL n) where
  carrier := {g | ∃ v : V n, v ⬝ᵥ u = 0 ∧ g.val = T u v}
  one_mem' := ⟨0,by simp,by simp [T]⟩
  mul_mem' := by
    rintro a b ⟨v,hv,ha⟩ ⟨w,hw,hb⟩
    refine ⟨v+w, by rw [add_dotProduct,hv,hw,add_zero],?_⟩
    change a.val*b.val = T u (v+w)
    rw [ha,hb,T_mul u v w hv]
  inv_mem' := by
    rintro a ⟨v,hv,ha⟩
    have hA : a*a = 1 := by
      apply Subtype.ext
      change a.val*a.val=(1:Mat n)
      rw [ha,T_sq u v hv]
    have hi : a⁻¹=a := by calc
      _ = (a*a)*a⁻¹ := by rw [hA,one_mul]
      _ = a := by simp
    exact ⟨v,hv,by rw [hi,ha]⟩

theorem rootGroup_commute (u : V n) {g h : BinarySL n}
    (hg : g ∈ rootGroup u) (hh : h ∈ rootGroup u) : Commute g h := by
  obtain ⟨v,hv,hG⟩ := hg
  obtain ⟨w,hw,hH⟩ := hh
  apply Subtype.ext
  change g.val*h.val=h.val*g.val
  rw [hG,hH,T_mul u v w hv,T_mul u w v hw,add_comm]

theorem raw_inv_mul (g : BinarySL n) : (g⁻¹).val*g.val=(1:Mat n) := by
  change (g⁻¹*g).val=(1:BinarySL n).val
  rw [inv_mul_cancel]

theorem raw_mul_inv (g : BinarySL n) : g.val*(g⁻¹).val=(1:Mat n) := by
  change (g*g⁻¹).val=(1:BinarySL n).val
  rw [mul_inv_cancel]

theorem conj_root_mem (g : BinarySL n) {h : BinarySL n} {u : V n} (hh : h ∈ rootGroup u) :
    MulAut.conj g h ∈ rootGroup (g.val *ᵥ u) := by
  obtain ⟨v,hv,he⟩ := hh
  refine ⟨v ᵥ* (g⁻¹).val,?_,?_⟩
  · rwa [Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,raw_inv_mul,Matrix.vecMul_one]
  · change g.val*h.val*(g⁻¹).val = _
    rw [he,T,T,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,raw_mul_inv,
      Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]

#print axioms T_sq
#print axioms element_basis
#print axioms rootGroup_commute
#print axioms conj_root_mem
end HS.AlmostSimple.BinaryRankOne
