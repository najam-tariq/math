module

public import Witness.ProjectiveBinaryRank
public import Mathlib.GroupTheory.GroupAction.Iwasawa

@[expose] public section

open Matrix
open scoped MatrixGroups Pointwise

namespace HS.AlmostSimple.TernaryRankOne

abbrev K := ZMod 3
abbrev V (n : ℕ) := Fin n → K
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) K

variable {n : ℕ}

def T (u v : V n) : Mat n := 1 + vecMulVec u v

private theorem vec_add (u x y : V n) :
    vecMulVec u (x+y) = vecMulVec u x + vecMulVec u y := by
  ext i j
  simp [vecMulVec_apply,mul_add]

theorem T_mul (u v w : V n) (h : v ⬝ᵥ u = 0) :
    T u v * T u w = T u (v+w) := by
  simp only [T,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,vecMulVec_mul_vecMulVec,
    h,zero_smul,vecMulVec_zero,add_zero,vec_add,add_assoc]

theorem T_cube (u v : V n) (h : v ⬝ᵥ u = 0) : (T u v)^3 = 1 := by
  have h2 : (v+v) ⬝ᵥ u=0 := by rw [add_dotProduct,h,add_zero]
  have h3 : v+v+v=0 := funext fun i =>
    (by decide : ∀ a : K, a+a+a=0) (v i)
  have hpow : (T u v)^3=(T u v*T u v)*T u v := by
    calc (T u v)^3 = (T u v)^2*T u v := pow_succ _ 2
      _ = (T u v*T u v)*T u v := by rw [pow_two]
  rw [hpow,T_mul u v v h,T_mul u (v+v) v h2,h3]
  simp [T]

def element (u v : V n) (h : v ⬝ᵥ u = 0) : SL(n,K) :=
  ⟨T u v,by
    have he := congrArg Matrix.det (T_cube u v h)
    rw [Matrix.det_pow,Matrix.det_one] at he
    exact (by decide : ∀ z : K, z^3=1 → z=1) _ he⟩

theorem element_basis (i j : Fin n) (h : i≠j) (a : K) :
    (element (Pi.single i 1) (Pi.single j a) (by rw [dotProduct_single_one]; simp [h])).val =
      Matrix.transvection i j a := by
  change 1+vecMulVec (Pi.single i 1) (Pi.single j a)=1+single i j a
  congr 1
  ext r s
  by_cases hr : r=i <;> by_cases hs : s=j <;> simp [vecMulVec_apply,Matrix.single,hr,hs,Ne.symm]

theorem mulVec_element (u v x : V n) (h : v ⬝ᵥ u = 0) :
    (element u v h).val *ᵥ x = x + (v ⬝ᵥ x) • u := by
  change (1+vecMulVec u v) *ᵥ x = _
  rw [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.vecMulVec_mulVec]
  congr 1
  ext i
  exact mul_comm _ _

def rootGroup (u : V n) : Subgroup (SL(n,K)) where
  carrier := {g | ∃ v : V n, v ⬝ᵥ u = 0 ∧ g.val = T u v}
  one_mem' := ⟨0,by simp,by simp [T]⟩
  mul_mem' := by
    rintro a b ⟨v,hv,ha⟩ ⟨w,hw,hb⟩
    refine ⟨v+w, by rw [add_dotProduct,hv,hw,add_zero],?_⟩
    change a.val*b.val = T u (v+w)
    rw [ha,hb,T_mul u v w hv]
  inv_mem' := by
    rintro a ⟨v,hv,ha⟩
    have hneg : (-v) ⬝ᵥ u=0 := by rw [neg_dotProduct,hv,neg_zero]
    let b := element u (-v) hneg
    have hB : a*b = 1 := by
      apply Subtype.ext
      change a.val*T u (-v)=(1:Mat n)
      rw [ha,T_mul u v (-v) hv,add_neg_cancel]
      simp [T]
    have hi : a⁻¹=b := by calc
      _ = a⁻¹*(a*b) := by rw [hB,mul_one]
      _ = b := by simp
    exact ⟨-v,hneg,by rw [hi]; rfl⟩

theorem rootGroup_commute (u : V n) {g h : SL(n,K)}
    (hg : g ∈ rootGroup u) (hh : h ∈ rootGroup u) : Commute g h := by
  obtain ⟨v,hv,hG⟩ := hg
  obtain ⟨w,hw,hH⟩ := hh
  apply Subtype.ext
  change g.val*h.val=h.val*g.val
  rw [hG,hH,T_mul u v w hv,T_mul u w v hw,add_comm]

theorem raw_inv_mul (g : SL(n,K)) : (g⁻¹).val*g.val=(1:Mat n) := by
  change (g⁻¹*g).val=(1:SL(n,K)).val
  rw [inv_mul_cancel]

theorem raw_mul_inv (g : SL(n,K)) : g.val*(g⁻¹).val=(1:Mat n) := by
  change (g*g⁻¹).val=(1:SL(n,K)).val
  rw [mul_inv_cancel]

theorem conj_root_mem (g : SL(n,K)) {h : SL(n,K)} {u : V n} (hh : h ∈ rootGroup u) :
    MulAut.conj g h ∈ rootGroup (g.val *ᵥ u) := by
  obtain ⟨v,hv,he⟩ := hh
  refine ⟨v ᵥ* (g⁻¹).val,?_,?_⟩
  · rwa [Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,raw_inv_mul,Matrix.vecMul_one]
  · change g.val*h.val*(g⁻¹).val = _
    rw [he,T,T,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,raw_mul_inv,
      Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]

#print axioms T_cube
#print axioms element_basis
#print axioms rootGroup_commute
#print axioms conj_root_mem
end HS.AlmostSimple.TernaryRankOne
